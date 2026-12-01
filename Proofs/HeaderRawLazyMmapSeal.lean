module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyBrkSeal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact initialized state after the first metadata mmap fallback. -/
def rawLazyMmapState (st : MallocngSt) (mb sec : BitVec 64) : MallocngSt :=
  let ap := mb + 4096#64
  { st with
    ctx := { emptyCtxFields with
      secret := sec
      initDone := 1#32
      brk := -1#64
      seq := st.ctx.seq
      availMeta := ap + 64#64
      availMetaCount := 100#64
      metaAllocShift := 1#64
      metaAreaHead := ap
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 }
    metaAreas := [{base := ap, next := 0#64}]
    mmapMetaAreas := st.mmapMetaAreas ++ [ap]
    guardPages := st.guardPages ++ [mb]
    mmapGuardPages := st.mmapGuardPages ++ [mb]
    availMetaPages := []
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({base := ap, next := 0#64} : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := st.masterDom ++ rangeAddrs mb 8192
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal mb (List.replicate 8192 0#8))
      ap (metaHdrBytes sec 0#64) }

/-- Reseal the actual mmap fallback's guard, activated page, mapping token,
context and saved caller storage into the complete next inflight core. -/
theorem raw_meta_lazy_mmap_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp mb sec : BitVec 64)
    (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hmb : mb ≠ 0#64) (halign : 4096 ∣ mb.toNat) (hfit : mb.toNat + 8192 ≤ 2^48)
    (hbrk : sf.brk = entry.brk) :
    let A := rawAllocatorAddrs rawMpl
    let ap := mb + 4096#64
    rawMetaReserveReturnStorage entry (entry.sp - 80#64) A.ctx mb 2#64 0#64 tp sec
        0#64 0#64 errnoVal 8192 ∗ ((A.ctx + 920#64) ↦₆₄ (-1#64)) ∗
      ((A.ctx + 8#64) ↦₃₂ 1#32) ∗ ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      ((A.ctx + 16#64) ↦₆₄ 0#64) ∗ ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
      memRegion (entry.sp - 16#64) 16 ∗ ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗ rawMetaCoreRest γ A st ∗
      ((A.libc + 3#64) ↦₈ 0#8) ∗ memRegion (entry.sp - 224#64) 80 ⊢
    ((ap + 24#64) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart sf.brk liveCost peakCost
        (rawLazyMmapState st mb sec) ∗ MallocngRuntime A tp ∗ stackFrame entry 224 := by
  dsimp only
  obtain ⟨hctx0, hma, hmma, hguard, hmguard, havail, hfree, hbump, _, hgroups, hdom, _⟩ :=
    hwf.initZero_wf hzero
  obtain ⟨hwfFail, hf, hb, _, _, _, _⟩ := lazyInit_brkFail_wf (sec := sec) hwf hzero
  have hroots : dynamicRootRegions st = [] := by
    simp only [dynamicRootRegions, hma, hguard, havail, hgroups, List.map_nil,
      List.filter_nil, List.append_nil]
  have hshift : emptyCtxFields.metaAllocShift = 0#64 := rfl
  obtain ⟨_, hwf', _, _, _, hrw, habs, hmap⟩ := slowPathC_trans hwfFail hInflight rfl hf hb
    rfl rfl mb hmb halign (by simpa only [hshift, BitVec.toNat_ofNat] using hfit) (by
      intro r hr
      change r ∈ dynamicRootRegions st at hr
      rw [hroots] at hr
      cases hr)
  simp only [hma, ne_eq, not_true_eq_false, dite_false, appendMetaArea,
    List.map_nil, hshift, BitVec.toNat_ofNat, Nat.zero_add,
    Nat.reduceMod, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    List.range_zero] at hwf'
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawLazyMmapState st mb sec) at hwf'
  change ByteMap (rawLazyMmapState st mb sec).masterDom (OwnedRwByte st)
      (writeBytesToMap st.byteVal mb (List.replicate 8192 0#8)) =
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal at hrw
  have hmaEq : appendMetaArea st.metaAreas (mb + 4096#64) =
      [{base := mb + 4096#64, next := 0#64}] := by simp [hma, appendMetaArea]
  rw [dite_eq_right (not_not_intro hma), hmaEq] at habs
  change (((mb + 4096#64) ↦ₛ metaHdrBytes sec 0#64) ∗
      ((mb + 4096#64 + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
      ByteMap (rawLazyMmapState st mb sec).masterDom (OwnedRwByte st)
        (writeBytesToMap st.byteVal mb (List.replicate 8192 0#8))) =
    ByteMap (rawLazyMmapState st mb sec).masterDom (OwnedRwByte (rawLazyMmapState st mb sec))
      (rawLazyMmapState st mb sec).byteVal at habs
  change (memMapped mb 8192 ∗ MappedSet st.masterDom (OwnedMappedByte st)) =
    MappedSet (rawLazyMmapState st mb sec).masterDom
      (OwnedMappedByte (rawLazyMmapState st mb sec)) at hmap
  have hap : (mb + 4096#64).toNat = mb.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hread : readBytesFromMap (rawLazyMmapState st mb sec).byteVal mb 4096 =
      List.replicate 4096 0#8 := by
    apply List.ext_getElem (by simp [readBytesFromMap_length])
    intro i hi _
    rw [readBytesFromMap_getElem, List.getElem_replicate]
    have hi' : i < 4096 := by simpa only [readBytesFromMap_length] using hi
    have hai : (mb + BitVec.ofNat 64 i).toNat = mb.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    dsimp only [rawLazyMmapState]
    rw [writeBytesToMap_out _ _ _ (by
      rw [metaHdrBytes_length]
      intro hin
      have := (inRegion_toNat (by omega)).mp hin
      omega), writeBytesToMap_in _ _ _ (by simp <;> omega) (by simp <;> omega), List.getElem_replicate]
  have hex := ProtNoneByteMap_extract_slice hwf'.masterDom_wf.1
    (keep := OwnedProtNoneByte (rawLazyMmapState st mb sec))
    (rawLazyMmapState st mb sec).byteVal mb (n := 4096) (by omega)
    (fun a ha => hwf'.masterDom_wf.2.1 a (Or.inr (Or.inl (Or.inl
      ⟨mb, by simp [rawLazyMmapState], ha⟩))))
    (fun a ha => Or.inl ⟨mb, by simp [rawLazyMmapState], ha⟩)
  have hrem : ProtNoneByteMap (rawLazyMmapState st mb sec).masterDom
      (fun a => OwnedProtNoneByte (rawLazyMmapState st mb sec) a ∧ ¬ InRegion mb 4096 a)
      (rawLazyMmapState st mb sec).byteVal = emp := by
    apply SetSep_empty
    intro a _ ⟨hp, hn⟩
    rcases hp with ⟨gp, hgp, ha⟩ | ⟨p, hp, _⟩
    · have heq : gp = mb := by simpa [rawLazyMmapState, hguard] using hgp
      exact hn (heq ▸ ha)
    · simp [rawLazyMmapState] at hp
  have hpn : ProtNoneByteMap (rawLazyMmapState st mb sec).masterDom
      (OwnedProtNoneByte (rawLazyMmapState st mb sec)) (rawLazyMmapState st mb sec).byteVal =
      (mb ↦ₙ List.replicate 4096 0#8) := by rw [hex, hread, hrem, sepConj_emp]
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      entry.brkStart sf.brk liveCost peakCost (rawLazyMmapState st mb sec) := by rwa [hbrk]
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawLazyMmapState st mb sec).ctx hwf'.ctx_lens.1 hwf'.ctx_lens.2.1 hwf'.ctx_lens.2.2.1 hwf'.ctx_lens.2.2.2.1
    (by rw [hwf'.ctx_lens.2.2.2.2.1]; rfl)
  have hmiddle : ctxMiddleBytes (rawLazyMmapState st mb sec).ctx = ctxMiddleBytes st.ctx := by
    rw [hctx0]; rfl
  have hcounter : st.ctx.mmapCounter = 0#32 := by rw [hctx0]; rfl
  unfold MallocngCoreStInflightA MallocngRuntime
  rw [pure_sepConj_of_true hwfF, hcells]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right errnoVal
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (raw_meta_lazy_stack_recover entry))))
  rw [raw_meta_zero_slot, ← habs, raw_meta_header_cells, hrw, hpn, ← hmap]
  have hpn0 : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal = emp := by
    simp only [hdom, ProtNoneByteMap, SetSep, BigSep]
  unfold rawMetaReserveReturnStorage rawMetaCoreRest
  simp only [CtxCells, hmiddle]
  rw [hpn0]
  simp only [rawLazyMmapState, hcounter, emptyCtxFields,
    ite_true, emp_sepConj, Nat.reduceSub, List.replicate_zero, pointsToBytesProtNone_nil, sepConj_assoc]
  rw [show (4056 : Nat) = 24 + 4032 by rfl, pointsToBytes_replicate_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceSub,
    ← raw_meta_libc_resolve, raw_meta_libc_addr, sepConj_assoc]
  apply Entails.pure_left
  intro _
  have hstack : entry.sp - 80#64 - 64#64 = entry.sp - 144#64 := by bv_arith
  rw [hstack]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
