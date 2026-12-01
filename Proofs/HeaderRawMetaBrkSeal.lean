module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveSeal
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitializedBrk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact next state after ordinary one-page metadata brk growth. -/
def rawMetaBrkState (st : MallocngSt) (ap : BitVec 64) : MallocngSt :=
  let bv0 := writeBytesToMap st.byteVal ap (List.replicate 4096 0#8)
  let bv1 := if hne : st.metaAreas ≠ [] then writeBytesToMap bv0
    (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else bv0
  { st with
    ctx := { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := 0#64
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64
      brk := ap + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas ap
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({base := ap, next := 0#64} : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := st.masterDom ++ rangeAddrs ap 4096
    byteVal := writeBytesToMap bv1 ap (metaHdrBytes st.ctx.secret 0#64) }

/-- Absorb the exact accepted-brk storage into its next full inflight
core. The new brk mapping token remains owned beside the complete core. -/
theorem raw_meta_brk_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (henabled : st.ctx.brk ≠ -1#64)
    (hfit : entry.brk.toNat + 4096 ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 entry.brk 4096)
    (hbrk : sf.brk = entry.brk + 4096#64) :
    let A := rawAllocatorAddrs rawMpl
    rawMetaBrkReturnStorage entry (entry.sp - 80#64) A.ctx entry.brk
        (entry.brk + 4096#64) st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail ∗
      memMapped entry.brk 4096 ∗ ((A.ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
      memRegion (entry.sp - 144#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      ((A.libc + 48#64) ↦₆₄ 4096#64) ∗ ((A.ctx + 8#64) ↦₃₂ 1#32) ∗
      ((A.ctx + 16#64) ↦₆₄ 0#64) ∗ memRegion (entry.sp - 16#64) 16 ∗
      rawMetaDisabledCoreRest γ A st ∗ memRegion (entry.sp - 224#64) 80 ⊢
    ((entry.brk + 24#64) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart sf.brk liveCost peakCost
        (rawMetaBrkState st entry.brk) ∗ MallocngRuntime A tp ∗ stackFrame entry 224 ∗
      memMapped entry.brk 4096 := by
  dsimp only
  have hfitB : (entry.brk + 4096#64).toNat ≤ 2^48 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hfit
  obtain ⟨_, _, hwf', _, _, _, habs, hpn, hmap⟩ := slowPathB2_trans hwf hInflight hinit
    hfree hbump henabled hfitB hdisj
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaBrkState st entry.brk) at hwf'
  change ((entry.brk ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
    ((entry.brk + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
    ByteMap (rawMetaBrkState st entry.brk).masterDom (OwnedRwByte st)
      (if hne : st.metaAreas ≠ [] then writeBytesToMap
        (writeBytesToMap st.byteVal entry.brk (List.replicate 4096 0#8))
        (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret entry.brk)
        else writeBytesToMap st.byteVal entry.brk (List.replicate 4096 0#8))) =
    ByteMap (rawMetaBrkState st entry.brk).masterDom (OwnedRwByte (rawMetaBrkState st entry.brk))
      (rawMetaBrkState st entry.brk).byteVal at habs
  change ProtNoneByteMap (rawMetaBrkState st entry.brk).masterDom
      (OwnedProtNoneByte (rawMetaBrkState st entry.brk)) (rawMetaBrkState st entry.brk).byteVal =
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal at hpn
  change MappedSet (rawMetaBrkState st entry.brk).masterDom
      (OwnedMappedByte (rawMetaBrkState st entry.brk)) =
    MappedSet st.masterDom (OwnedMappedByte st) at hmap
  have hout (a : BitVec 64) (ha : a ∈ st.masterDom) :
      ¬ InRegion entry.brk 4096 a := by
    obtain ⟨r, hr, hin⟩ := hwf.masterDom_wf.2.2 a ha
    intro hm
    exact (outsideRegion_iff_not_inRegion r.1 r.2 a).mp
      ((hdisj r hr).outside hm (by omega)) hin
  have hrw : ByteMap (rawMetaBrkState st entry.brk).masterDom (OwnedRwByte st)
      (if hne : st.metaAreas ≠ [] then writeBytesToMap
        (writeBytesToMap st.byteVal entry.brk (List.replicate
          4096 0#8))
        (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret entry.brk)
        else writeBytesToMap st.byteVal entry.brk (List.replicate
          4096 0#8)) =
      ByteMap st.masterDom (OwnedRwByte st)
        (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
          (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret entry.brk)
          else st.byteVal) := by
    unfold ByteMap
    rw [show (rawMetaBrkState st entry.brk).masterDom = st.masterDom ++
      rangeAddrs entry.brk 4096 from rfl,
      SetSep_append_right_empty _ (fun a ha hp =>
        hout a (hwf.masterDom_wf.2.1 a (Or.inl hp))
          ((mem_rangeAddrs_iff_inRegion entry.brk (by omega) a).mp ha))]
    refine SetSep_congr (fun _ _ => Iff.rfl) ?_
    intro a ha _
    have hn : ¬ InRegion entry.brk (List.replicate
        4096 0#8).length a := by
      simpa only [List.length_replicate] using hout a ha
    split <;> simp only [writeBytesToMap, hn, dite_false]
  rw [hrw] at habs
  have htail := (raw_meta_tail_frame hwf entry.brk).2
  have hctx := metaAreas_ctx_eqs (st' := rawMetaBrkState st entry.brk)
    hwf rfl rfl rfl rfl rfl
  have hnewhead : (if st.ctx.metaAreaTail = 0#64 then entry.brk else st.ctx.metaAreaHead) =
      (rawMetaBrkState st entry.brk).ctx.metaAreaHead := by
    by_cases hn : st.metaAreas = []
    · simp only [(hctx.2.2.2.2.1 hn).1, ite_true]
      exact (hctx.2.2.2.2.1 hn).2.symm
    · have ht : st.ctx.metaAreaTail ≠ 0#64 := by
        intro hz
        have hf := (hctx.2.2.2.2.2 hn).2.2
        simp only [hz, BEq.rfl] at hf
        contradiction
      simp only [ite_eq_right ht]
      exact (hctx.2.2.2.2.2 hn).2.1
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    simpa [hfree, CircularDllWf] using hwf.free_bump_metas_wf.1
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      entry.brkStart sf.brk liveCost peakCost (rawMetaBrkState st entry.brk) := by rwa [hbrk]
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaBrkState st entry.brk).ctx hwf'.ctx_lens.1 hwf'.ctx_lens.2.1 hwf'.ctx_lens.2.2.1
    hwf'.ctx_lens.2.2.2.1 (by rw [hwf'.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA MallocngRuntime
  rw [pure_sepConj_of_true hwfF, hcells]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right errnoVal
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (raw_meta_lazy_stack_recover entry)))))
  rw [raw_meta_zero_slot, ← habs, raw_meta_header_cells, ← htail, hpn, hmap]
  unfold rawMetaBrkReturnStorage rawMetaDisabledCoreRest rawMetaCoreExceptRw
  rw [hnewhead]
  simp only [CtxCells, rawMetaBrkState, hinit, hhead]
  rw [show (4056 : Nat) = 24 + 4032 by rfl, pointsToBytes_replicate_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
