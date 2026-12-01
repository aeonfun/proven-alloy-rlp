module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkRebuild
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original successful-growth comparison and context commit over the whole
old concrete core. Exactly the count/brk words change; all dynamic ownership
and static resources reach actual activation, with no allocator premise. -/
theorem tierCAllocatorVm_meta_brk_commit_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hneg : st.ctx.brk ≠ -1#64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 296#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = brk + 4096#64)
    (hx22 : s0.readReg64 .x22 = brk + 4096#64)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + 672#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x22 = brk + 4096#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaBrkActivationMemory γ A st brk)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st := hw
  have hmode := hw.brk_mode_wf.1 ⟨hinit, hneg⟩
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx (tierCAllocatorMetaBrkContext st brk)
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    (by change st.ctx.seqPad.length = 7; rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA tierCAllocatorMetaBrkActivationMemory
  rw [pure_sepConj_of_true hwA, hctx, hctxAfter]
  have hcall := tierCAllocatorVm_meta_grow_commit s0 (brk + 4096#64)
    0#64 st.ctx.brk hpc hrun hcl hx0 hx22 hx20 hx24
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hmode.2.2.1]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, tierCAllocatorMetaBrkContext, ctxMiddleBytes]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
