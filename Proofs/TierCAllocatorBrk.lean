module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng

/-- Removing writable bytes cannot promote a previously mapped byte. -/
theorem tierCAllocatorVm_unmapWritable_upgrade (m : Memory) (base : BitVec 64)
    (len : Nat) (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade m (m.unmapWritable base len) ivs := by
  intro a _ hr
  apply Or.inl
  rw [Memory.perm_unmapWritable] at hr
  split at hr
  · contradiction
  · exact hr

/-- Every branch of the real brk handler satisfies the permission invariant:
query, rejected grow/shrink, successful grow/shrink, and physical OOM. No
alignment, mapping, successful-allocation or resource premise is required. -/
theorem tierCAllocatorVm_execBrk_upgrade (s : State) (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade s.mem (execBrk s).mem ivs := by
  unfold execBrk
  dsimp only
  repeat' split
  all_goals first
    | exact heapRwUpgrade_of_perm _ _ ivs (fun _ => rfl)
    | exact tierCAllocatorVm_unmapWritable_upgrade _ _ _ ivs
    | exact heapRwUpgrade_mapZero _ _ _ ivs

/-- The same unconditional invariant for every branch of standard munmap. -/
theorem tierCAllocatorVm_execMunmap_upgrade (s : State) (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade s.mem (execMunmap s).mem ivs := by
  unfold execMunmap
  dsimp only
  repeat' split
  all_goals first
    | exact heapRwUpgrade_of_perm _ _ ivs (fun _ => rfl)
    | exact heapRwUpgrade_unmapNonFrozen _ _ _ ivs

/-- An actual standard-handler CPU step with X8=SYS_BRK preserves physical
conservation and forbids unrelated RW upgrades, whether it is the actual
query/growth SVC or an ordinary instruction. Together with the checked body
prefixes, this covers the in-body syscalls without assuming their outcome. -/
theorem tierCAllocatorVm_brk_step {P : Program} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (hx8 : s0.readReg64 .x8 = SYS_BRK) (hstep : Step P s0 sf)
    (ivs : List (BitVec 64 × Nat)) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  have hpolicy : HeapAllocSvcState s0 := ⟨Or.inl hx8, fun he =>
    False.elim ((by decide : SYS_BRK ≠ SYS_MPROTECT) (hx8.symm.trans he))⟩
  refine ⟨heap_physPlusRw_step hn hs (fun _ => hpolicy) hstep, ?_⟩
  cases hstep with
  | @exec inst hr hf =>
    by_cases hi : inst.isSvc0 = true
    · have he : inst = .system false 0#16 := by
        cases inst <;> simp [Instr.isSvc0] at hi
        rcases hi with ⟨rfl, rfl⟩
        rfl
      subst inst
      rw [Program.evalInst_svc0, hs, evalSvc_standard]
      change HeapRwUpgrade s0.mem (execSyscall s0).mem ivs
      rw [execSyscall_brk s0 hx8]
      exact tierCAllocatorVm_execBrk_upgrade s0 ivs
    · have hi' : inst.isSvc0 = false := Bool.eq_false_iff.mpr hi
      rw [evalInst_eq_execInst_of_not_isSvc0 _ hi']
      exact heapRwUpgrade_of_perm _ _ ivs (execInst_vmFields_of_not_isSvc0 hi' s0).perm_eq
  | halt_unmapped _ _ _ => exact heapRwUpgrade_of_perm _ _ ivs (fun _ => rfl)
  | extern _ he _ _ => rw [hn s0.pc] at he; nomatch he
  | extern_fault _ he _ => rw [hn s0.pc] at he; nomatch he

end CaseStudies.AlloyRlp.Proofs
