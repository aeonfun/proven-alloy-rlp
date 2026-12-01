module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableWrappers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem appendWritableSvc_eval (s : State) : evalSvc appendWritableSvc s = appendWritableSvc s := by
  classical
  by_cases h : AppendKeepsWritable s.mem (allocMallocng s).mem
  · have hv := evalSvc_allocMallocng s
    unfold evalSvc at hv ⊢
    rw [appendWritableSvc_eq h]
    exact hv
  · have he : appendWritableSvc s = s.setStatus (.Exception "noncanonical writable permission change") := by
      simp [appendWritableSvc, h]
    unfold evalSvc
    rw [he]
    cases s
    simp [State.setStatus]

theorem appendWritableSvc_standard {s : State}
    (hg : (appendWritableSvc s).status = .Running ∨
      (appendWritableSvc s).status = .OutOfMemory) :
    appendWritableSvc s = Syscall.standard s := by
  have he := appendWritableSvc_good hg
  rw [he] at hg ⊢
  exact append_alloc_eq_standard_of_good hg

theorem appendWritableSvc_keepsFrozen : SvcKeepsFrozen appendWritableSvc := by
  intro s
  classical
  unfold appendWritableSvc
  split
  · unfold allocMallocng
    split
    · exact ⟨Memory.KeepsFrozenCells.refl s.mem, rfl, rfl⟩
    · exact svcKeepsFrozen_alloc s
  · exact ⟨Memory.KeepsFrozenCells.refl s.mem, rfl, rfl⟩

theorem appendWritableSvc_sanitized : MallocngSanitizedSvc appendWritableSvc := by
  intro s hrun hx hp hf hz hn ho
  have he := appendWritableSvc_good (Or.inr ho)
  rw [he] at ho
  exact append_allocSvc_sanitized s hrun hx hp hf hz hn ho

theorem appendWritable_step {P : Program} {s t : State}
    (hn : ∀ pc, P.externAt? pc = none)
    (hs : Step (P.withSvc appendWritableSvc) s t) : AppendKeepsWritable s.mem t.mem := by
  cases hs with
  | @exec inst _ _ =>
    by_cases hsvc : inst.isSvc0 = true
    · have hi : inst = .system false 0#16 := by
        cases inst <;> simp [Instr.isSvc0] at hsvc
        rcases hsvc with ⟨rfl, rfl⟩
        rfl
      subst inst
      rw [Program.evalInst_svc0, Program.withSvc_svc, appendWritableSvc_eval]
      exact appendWritableSvc_keeps s
    · rw [evalInst_eq_execInst_of_not_isSvc0 (Bool.eq_false_iff.mpr hsvc)]
      exact AppendKeepsWritable.of_perm (execInst_vmFields_of_not_isSvc0
        (Bool.eq_false_iff.mpr hsvc) s).perm_eq
  | halt_unmapped _ _ _ => exact AppendKeepsWritable.refl _
  | extern _ he _ _ => rw [Program.withSvc_externAt?, hn] at he; cases he
  | extern_fault _ he _ => rw [Program.withSvc_externAt?, hn] at he; cases he

theorem appendWritable_steps {P : Program} {s t : State}
    (hn : ∀ pc, P.externAt? pc = none)
    (hs : Steps (P.withSvc appendWritableSvc) s t) : AppendKeepsWritable s.mem t.mem := by
  induction hs with
  | refl _ => exact AppendKeepsWritable.refl _
  | step h _ ih => exact (appendWritable_step hn h).trans ih

end CaseStudies.AlloyRlp.Proofs
