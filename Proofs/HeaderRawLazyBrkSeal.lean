module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAvailableCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The state after lazy initialization and accepted two-page brk growth. -/
def rawLazyBrkState (st : MallocngSt) (brkStart sec : BitVec 64) : MallocngSt :=
  let ap := brkStart + 4096#64
  { st with
    ctx := { st.ctx with
      secret := sec
      initDone := 1#32
      availMeta := ap + 64#64
      availMetaCount := 100#64
      metaAreaHead := ap
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64
      brk := brkStart + 8192#64 }
    metaAreas := [{base := ap, next := 0#64}]
    guardPages := [brkStart]
    bumpMetas := (List.range 100).map
      (fun j => ({base := ap, next := 0#64} : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := rangeAddrs brkStart 8192
    byteVal := writeBytesToMap (fun _ => 0#8) ap (metaHdrBytes sec 0#64) }

theorem raw_meta_lazy_stack_recover (entry : State) :
    rawMetaSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 16#64) 16 ∗
      memRegion (entry.sp - 144#64) 64 ∗ memRegion (entry.sp - 224#64) 80 ⊢
    stackFrame entry 224 := by
  unfold stackFrame
  rw [memRegion_split_sub entry.sp 224 80 144,
    memRegion_split_sub entry.sp 144 64 80,
    memRegion_split_sub entry.sp 80 64 16,
    memRegion_cells (entry.sp - 80#64) 8 (by decide)]
  cells_unfold
  unfold rawMetaSavedRegs
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right (entry.readReg64 .fp)
  apply Entails.sepExists_right (entry.readReg64 .lr)
  apply Entails.sepExists_right (entry.readReg64 .x19)
  apply Entails.sepExists_right (entry.readReg64 .x20)
  apply Entails.sepExists_right (entry.readReg64 .x21)
  apply Entails.sepExists_right (entry.readReg64 .x22)
  apply Entails.sepExists_right (entry.readReg64 .x23)
  apply Entails.sepExists_right (entry.readReg64 .x24)
  sep_entail

/-- Seal the exact accepted-brk storage returned by the actual lazy path.
The existing invariant and the actual growth bound suffice. Both fresh
mapping tokens remain explicitly owned alongside the complete next core;
no old map, runtime, auxiliary or caller resource is dropped. -/
theorem raw_meta_lazy_brk_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp sec : BitVec 64)
    (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hfit : entry.brk.toNat + 8192 ≤ 2^48) (hbrk : sf.brk = entry.brk + 8192#64) :
    let A := rawAllocatorAddrs rawMpl
    let ap := entry.brk + 4096#64
    rawMetaBrkReturnStorage entry (entry.sp - 80#64) A.ctx ap (entry.brk + 8192#64)
        sec 0#64 0#64 ∗
      (entry.brk ↦ₙ List.replicate 4096 0#8) ∗ memMapped entry.brk 4096 ∗
      memMapped ap 4096 ∗ ((A.ctx + 48#64) ↦₆₄ 0#64) ∗
      memRegion (entry.sp - 144#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      ((A.libc + 48#64) ↦₆₄ 4096#64) ∗ ((A.ctx + 8#64) ↦₃₂ 1#32) ∗
      ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗ ((A.ctx + 16#64) ↦₆₄ 0#64) ∗
      ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗ memRegion (entry.sp - 16#64) 16 ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      rawMetaCoreRest γ A st ∗ ((A.libc + 3#64) ↦₈ 0#8) ∗ memRegion (entry.sp - 224#64) 80 ⊢
    ((ap + 24#64) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart sf.brk liveCost peakCost
        (rawLazyBrkState st entry.brkStart sec) ∗
      MallocngRuntime A tp ∗ stackFrame entry 224 ∗ memMapped entry.brkStart 8192 := by
  dsimp only
  have hbrk0 := (hwf.initZero_wf hzero).2.2.2.2.2.2.2.2.2.2.2
  have hfit' : (entry.brkStart + 8192#64).toNat ≤ 2^48 := by
    rw [← hbrk0, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hfit
  obtain ⟨_, _, hwf', _, hrw, hpn, habs, hguard, hmap⟩ :=
    slowPathB1_trans hwf hInflight hzero sec hfit'
  change MallocngWFInflight (inflight + 1) _ _ _ _ _
    (rawLazyBrkState st entry.brkStart sec) at hwf'
  change (((entry.brkStart + 4096#64) ↦ₛ metaHdrBytes sec 0#64) ∗
    ((entry.brkStart + 4096#64 + 64#64) ↦ₛ List.replicate 4032 0#8)) =
    ByteMap (rawLazyBrkState st entry.brkStart sec).masterDom
      (OwnedRwByte (rawLazyBrkState st entry.brkStart sec))
      (rawLazyBrkState st entry.brkStart sec).byteVal at habs
  change (entry.brkStart ↦ₙ List.replicate 4096 0#8) =
    ProtNoneByteMap (rawLazyBrkState st entry.brkStart sec).masterDom
      (OwnedProtNoneByte (rawLazyBrkState st entry.brkStart sec))
      (rawLazyBrkState st entry.brkStart sec).byteVal at hguard
  change MappedSet (rawLazyBrkState st entry.brkStart sec).masterDom
    (OwnedMappedByte (rawLazyBrkState st entry.brkStart sec)) =
      MappedSet st.masterDom (OwnedMappedByte st) at hmap
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      entry.brkStart sf.brk liveCost peakCost (rawLazyBrkState st entry.brkStart sec) := by
    rwa [hbrk, hbrk0]
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawLazyBrkState st entry.brkStart sec).ctx hact huse hunmap hbounce hpadLen
  have hctx0 := (hwf.initZero_wf hzero).1
  have hpages : st.ctx.availMetaAreaCount = 0#64 := by rw [hctx0]; rfl
  have hshift : st.ctx.metaAllocShift = 0#64 := by rw [hctx0]; rfl
  have hfree : st.ctx.freeMetaHead = 0#64 := by rw [hctx0]; rfl
  unfold MallocngCoreStInflightA MallocngRuntime
  rw [pure_sepConj_of_true hwfF, hcells]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right errnoVal
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (raw_meta_lazy_stack_recover entry)))))
  rw [raw_meta_zero_slot, ← habs, raw_meta_header_cells,
    memMapped_split entry.brkStart 4096 4096 (by decide)]
  unfold rawMetaBrkReturnStorage rawMetaCoreRest
  rw [hrw, hpn, ← hguard, hmap]
  simp only [CtxCells, rawLazyBrkState, hbrk0, hpages, hshift, hfree,
    ite_true, emp_sepConj]
  rw [show (4056 : Nat) = 24 + 4032 by rfl, pointsToBytes_replicate_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_entail

/-- The completely resealed accepted-brk result, retaining its fresh
virtual-address tokens as well as the next authoritative heap core. -/
def rawLazyBrkSealed [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ∃∗ sec : BitVec 64,
    ⌜sf.readReg64 .x0 = entry.brkStart + 4096#64 + 24#64 ∧
      sf.brk = entry.brk + 8192#64 ∧ entry.brk.toNat + 8192 ≤ 2^48⌝ ∗
    ((entry.brkStart + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
      entry.brkStart sf.brk liveCost peakCost (rawLazyBrkState st entry.brkStart sec) ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 224 ∗
    memMapped entry.brkStart 8192

set_option maxHeartbeats 400000 in
theorem raw_meta_lazy_changed_brk_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hchanged : sf.brk ≠ entry.brk) :
    rawLazyInitialStorage entry st γ tp errnoVal sf ∗
      rawMetaCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
      (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗
      memRegion (entry.sp - 224#64) 80 ⊢
    rawLazyBrkSealed entry sf st inflight liveCost peakCost γ tp := by
  unfold rawLazyInitialStorage
  rw [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro sec
  unfold rawMetaInitialStorage
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro usedBrk
  cases usedBrk with
  | false =>
    simp only [Bool.false_eq_true, ite_false, sepExists_sepConj_left, sepConj_assoc]
    apply Entails.sepExists_elim
    intro mb
    apply Entails.pure_left
    intro hfalse
    exact (hchanged hfalse.1).elim
  | true =>
    simp only [ite_true, sepConj_assoc]
    apply Entails.pure_left
    rintro ⟨hbrk, hx0, hfit⟩
    unfold rawLazyBrkSealed
    apply Entails.sepExists_right sec
    have hbrk0 := (hwf.initZero_wf hzero).2.2.2.2.2.2.2.2.2.2.2
    apply Entails.pure_right ⟨by rwa [hbrk0] at hx0, hbrk, hfit⟩
    have hseal := raw_meta_lazy_brk_seal entry sf st inflight liveCost peakCost γ tp sec errnoVal
      hwf hInflight hzero hfit hbrk
    rw [hbrk0] at hseal
    refine Entails.trans ?_ hseal
    simp only [raw_meta_context_addr, ← raw_meta_libc_resolve, raw_meta_libc_addr, hbrk0]
    have hstack : entry.sp - 80#64 - 64#64 = entry.sp - 144#64 := by bv_arith
    rw [hstack]
    sep_frame

/-- Complete actual lazy metadata execution with the accepted brk branch
fully resealed. The alternative retains its exact reservation storage;
terminal OOM and all physical/RW guarantees are unchanged. -/
theorem raw_meta_lazy_core_brk_resealed [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        RawMetaInitialMapping s0 sf 8192)
        (fun sf => if sf.brk = s0.brk then
          ∃∗ errnoVal : BitVec 32,
            rawLazyInitialStorage s0 st γ tp errnoVal sf ∗ rawMetaCoreRest γ A st ∗
            ((A.libc + 3#64) ↦₈ 0#8) ∗ memRegion (s0.sp - 224#64) 80
          else rawLazyBrkSealed s0 sf st inflight liveCost peakCost γ tp))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem 8192) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hpre : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) ⊢
    ⌜MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun hwf =>
      Entails.pure_right hwf (Entails.pure_right hwf (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  refine SepWP.mono
    (raw_meta_lazy_core_return s0 st inflight liveCost peakCost γ tp hzero
      hpc hrun hsp htp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  dsimp only
  by_cases hsame : sf.brk = s0.brk
  · rw [ite_eq_left hsame]
    exact Entails.refl _
  · rw [ite_eq_right hsame]
    apply Entails.sepExists_elim
    intro errnoVal
    exact raw_meta_lazy_changed_brk_seal s0 sf st inflight liveCost peakCost γ tp
      errnoVal hwf hInflight hzero hsame

end CaseStudies.AlloyRlp.Proofs.Raw
