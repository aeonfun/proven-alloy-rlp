module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSecretCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original saved registers before the slow path saves X21 through X24. -/
def tierCAllocatorMetaInitSaved (sp : BitVec 64) (s0 : State) : SepProp :=
  (sp ↦₆₄ s0.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ s0.readReg64 .lr) ∗
  ((sp + 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((sp + 24#64) ↦₆₄ s0.readReg64 .x20)

/-- Actual original entry saves its frame and takes the zero-init flag branch
into lazy secret initialization. Every register and context read comes from
real block25 instructions; the full original concrete core is preserved. -/
theorem tierCAllocatorVm_meta_uninitialized_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 92#64) s0
      (stackFrame s0 80 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧ sf.spAligned = true ∧
        sf.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
        CalleeSavedPreserved ((s0.writeReg64 .x20
          (Obj.pageOf (nestedMpl.ρ "__malloc_context"))).writeReg64 .fp (s0.sp - 80#64)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
          tierCAllocatorMetaInitSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  rw [tierCAllocatorMetaPendingCore_open hwA]
  simp only [tierCAllocatorMetaPendingCore, CtxCells, A, tierCAllocator_addrs,
    heapMallocngAddrs, mallocngAddrsOfPlacement, hinit, tierCAllocatorMetaInitSaved]
  wp_conv_pre =>
    simp only [stackFrame, show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_steps
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [CalleeSavedPreserved, MallocngProcPreserved, State.spAligned, arm64_norm, _hp]
    exact beq_iff_eq.mp hsp
  · sep_entail

end CaseStudies.AlloyRlp.Proofs
