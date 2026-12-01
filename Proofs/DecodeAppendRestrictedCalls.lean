module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorTight

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The restricted dispatcher preserves the same frozen cells and process
fields required by instruction evaluation. -/
theorem append_allocSvc_keepsFrozen : Arm64.SvcKeepsFrozen allocMallocng := by
  intro s
  unfold allocMallocng
  split
  · exact ⟨Memory.KeepsFrozenCells.refl s.mem, rfl, rfl⟩
  · exact Arm64.svcKeepsFrozen_alloc s

/-- An interface identity used by the proof translation below. It assumes no
allocator behavior: both actual allocator entries are proved in this module. -/
def appendProvedAllocator (J : MallocngIface) (_mpl : MultiPlacement) : Prop := J = mallocngIface

theorem appendRestricted_malloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng) (tchMpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (allocatorMallocSpec J allocMallocng γ A) (tchMpl.base 22))) := by
  dsimp only
  have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
  change J = mallocngIface at hJ
  cases hJ
  have hcall := appendAllocator_malloc_tight allocMallocng append_allocSvc_valid γ
    ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]
        exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (Program.withSvc_svc ..)
  refine subroutine_ok_mono hcall (fun _ _ _ hp => hp) (fun _ _ _ _ hq => ?_)
    (hoom := fun _ _ _ _ ho => ?_)
  · dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, allocatorMallocSpec,
      ToBaseSpec.toSpec] at hq ⊢
    simp only [sepConj_assoc] at hq ⊢
    rw [satisfies_pure_sepConj] at hq ⊢
    exact ⟨⟨hq.1.1, MallocngCallAccounting.tight_to_step hq.1.2⟩, hq.2⟩
  · dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, allocatorMallocSpec,
      ToBaseSpec.toSpec] at ho ⊢
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨ho.1.to_oomCond (Nat.le_refl _), ho.2⟩

theorem appendRestricted_realloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng) (tchMpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (allocatorReallocSpec J allocMallocng γ A) (tchMpl.base 30))) := by
  dsimp only
  have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
  change J = mallocngIface at hJ
  cases hJ
  have hcall := appendAllocator_realloc_tight allocMallocng append_allocSvc_valid γ
    ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]
        exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (Program.withSvc_svc ..)
  refine subroutine_ok_mono hcall (fun _ _ _ hp => hp) (fun _ _ _ _ hq => hq)
    (hoom := fun _ _ _ _ ho => ?_)
  dsimp only [MultiPlacedLib.withCodeLoaded, mallocngReallocTightSpec, allocatorReallocSpec,
    ToBaseSpec.toSpec] at ho ⊢
  rw [satisfies_pure_sepConj] at ho ⊢
  exact ⟨ho.1.to_oomCond (by split <;> omega), ho.2⟩

/-- Pure traces lift to the restricted dispatcher with every VM field preserved. -/
theorem append_steps_lift_noSyscalls {prog : Program}
    (hext : ∀ pc, prog.externAt? pc = none) (hsvc : prog.svc = allocMallocng)
    {sa sf : State} (hsteps : Steps (prog.withSvc noSyscalls) sa sf) (hrun_f : sf.status = .Running) :
    Steps prog sa sf ∧ ProofLib.NonSyscallPreserved sa sf := by
  induction hsteps with
  | refl _ => exact ⟨Steps.refl _, ProofLib.NonSyscallPreserved.refl _⟩
  | @step s1 s2 _ h1 hrest ih =>
    have hrun2 : s2.status = .Running := by
      cases hrest with
      | refl => exact hrun_f
      | step hs2 _ => exact hs2.running_of_step
    cases h1 with
    | halt_unmapped _ _ _ => cases hrun2
    | extern _ hex _ _ => rw [Program.withSvc_externAt?, hext] at hex; cases hex
    | extern_fault _ hex _ => rw [Program.withSvc_externAt?, hext] at hex; cases hex
    | @exec inst hrun1 hfm =>
      have hfm' : prog.fetchMem s1.mem s1.pc = some inst := hfm
      have hnot_svc0 : inst.isSvc0 = false := by
        cases ht : inst.isSvc0 with
        | false => rfl
        | true =>
          cases inst with
          | system isHalt imm =>
            cases isHalt with
            | true => simp [Instr.isSvc0] at ht
            | false =>
              simp only [Instr.isSvc0, Bool.not_false, Bool.true_and, beq_iff_eq] at ht
              subst ht
              simp [Program.evalInst, Program.withSvc, execInstWithSvc_svc0, noSyscalls,
                State.setStatus] at hrun2
          | _ => simp [Instr.isSvc0] at ht
      have heval_no : (prog.withSvc noSyscalls).evalInst inst s1 = execInst inst s1 :=
        evalInst_eq_execInst_of_not_isSvc0 hnot_svc0 s1
      have heval_p : prog.evalInst inst s1 = execInst inst s1 :=
        evalInst_eq_execInst_of_not_isSvc0 hnot_svc0 s1
      have hstep_p : Step prog s1 ((prog.withSvc noSyscalls).evalInst inst s1) := by
        rw [heval_no, ← heval_p]
        exact Step.exec hrun1 hfm'
      have hnsp1 : ProofLib.NonSyscallPreserved s1 ((prog.withSvc noSyscalls).evalInst inst s1) := by
        rw [heval_no]
        exact ProofLib.execInst_nonSyscallPreserved_of_not_isSvc0 hnot_svc0 s1
      obtain ⟨hsteps_rest, hnsp_rest⟩ := ih hrun_f
      exact ⟨Steps.step hstep_p hsteps_rest, hnsp1.trans hnsp_rest⟩


end CaseStudies.AlloyRlp.Proofs
