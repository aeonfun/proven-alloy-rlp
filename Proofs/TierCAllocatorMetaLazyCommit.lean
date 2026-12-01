module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual post-decommit context count/brk stores and branch to activation,
over the complete pending core. These real writes establish precisely the
context consumed by the full lazy successor reconstruction. -/
theorem tierCAllocatorVm_meta_lazy_commit [RlpTierCHeapPlaced]
    (s0 : State) (γ : GhostName) (st : MallocngSt) (brkStart secret : BitVec 64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 508#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx22 : s0.readReg64 .x22 = brkStart + 8192#64)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + 672#64) s0
      (tierCAllocatorMetaPendingCore γ A st
        { st.ctx with secret := secret, initDone := 1#32, brk := brkStart })
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x0 = 1#64 ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaPendingCore γ A st
          { st.ctx with secret := secret, initDone := 1#32, availMetaAreaCount := 1#64, brk := brkStart + 8192#64 })) := by
  dsimp only
  simp only [tierCAllocatorMetaPendingCore, tierCAllocator_addrs, heapMallocngAddrs]
  simp only [CtxCells, mallocngAddrsOfPlacement, ctxMiddleBytes]
  simp only [Reg.x20, Reg.x22, Reg.x24] at hx20 hx22 hx24
  wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
