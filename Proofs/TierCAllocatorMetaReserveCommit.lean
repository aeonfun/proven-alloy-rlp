module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveTransition
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Context after the real reserve commit, before page promotion. The
counter, shift and next page retain exact wrapping machine arithmetic. -/
def tierCAllocatorMetaReserveContext (st : MallocngSt) (mb : BitVec 64) : CtxFields :=
  { st.ctx with
    availMetaAreaCount := BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) - 1#64
    metaAllocShift := st.ctx.metaAllocShift + 1#64
    availMetaAreas := mb + 4096#64 }

/-- Old core memory after reserve context commit. The newly reserved batch
is owned separately until promotion and activation rebuild the full WF. -/
def tierCAllocatorMetaReserveCommittedMemory (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (mb : BitVec 64) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ (tierCAllocatorMetaReserveContext st mb).toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Actual reserve success comparison, guard skip, counter/shift/page
stores and alignment branch over the entire old concrete core. No model WF
is assumed for the intermediate committed memory. -/
theorem tierCAllocatorVm_meta_reserve_commit_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (mb : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hne : mb ≠ -1#64) (hal : 4096 ∣ mb.toNat) (hfit : mb.toNat + 4096 < 2^64)
    (hpc : s0.pc = tierCMetaReservePl25.base + 368#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = mb)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hx23 : s0.readReg64 .x23 = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let scale := BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1))
    SepWP (tierCMetaReservePC25.rebase tierCMetaReservePl25.base (fun _ => none))
      (tierCMetaReservePl25.base + 548#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x22 = scale - 1#64 ∧
        sf.readReg64 .x23 = nestedMpl.ρ "__malloc_context" ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved ((s0.writeReg64 .x21 (mb + 4096#64)).writeReg64 .x22 (scale - 1#64)) sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaReserveCommittedMemory γ A st mb)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx (tierCAllocatorMetaReserveContext st mb)
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    (by change st.ctx.seqPad.length = 7; rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA tierCAllocatorMetaReserveCommittedMemory
  rw [pure_sepConj_of_true hwA, hctx, hctxAfter]
  have hcall := tierCAllocatorVm_meta_reserve_commit s0 mb
    (BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    st.ctx.metaAllocShift st.ctx.availMetaAreaCount st.ctx.availMetaAreas
    hpc hrun hcl hx0 hne hx22 hx23 hx24 hal hfit
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, tierCAllocatorMetaReserveContext, ctxMiddleBytes]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
