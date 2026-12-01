module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorPolicy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual metadata brk query, including standard SVC, cannot consume
physical memory or change permissions. It executes for arbitrary incoming
registers and returns the real current break in X0. -/
theorem raw_meta_brk_query_complete [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 436#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = s0.brk ∧ sf.brk = s0.brk ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0) emp) := by
  unfold MallocngProcPreserved physPlusRw
  wp_steps
  refine SepWP.step_svc_brk_query (by wp_norm_lhs) (by simp [arm64_norm, *])
    (by wp_close_fetch_cl) (by simp [arm64_norm]) (by simp [arm64_norm]) ?_ ?_
  · wp_done
  · change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    change execSyscall _ = _
    exact execSyscall_brk _ (by simp [arm64_norm])

/-- A brk handler does not promote any previously mapped non-RW byte.
This includes growth, shrinkage, rejection and terminal OOM. -/
theorem raw_brk_upgrade (s : State) (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade s.mem (execBrk s).mem ivs := by
  unfold execBrk
  dsimp only
  repeat' split
  all_goals first
    | exact heapRwUpgrade_of_perm _ _ ivs (fun _ => rfl)
    | exact heapRwUpgrade_mapZero _ _ _ ivs
    | (intro a _ hr
       apply Or.inl
       change (s.mem.unmapWritable _ _).perm a = some Perm.rw at hr
       rw [Memory.perm_unmapWritable] at hr
       split at hr
       · contradiction
       · exact hr)

/-- Physical conservation for the real brk handler on every outcome,
including insufficient physical memory. The instruction prefixes in
HeaderRawAllocatorPolicy establish the syscall-number premise. -/
theorem raw_brk_physical (s : State) (hx8 : s.readReg64 .x8 = SYS_BRK) :
    physPlusRw (execBrk s) = physPlusRw s := by
  have h := heap_physPlusRw_standardSvc s (raw_brk_svc_policy s hx8)
  rw [evalSvc_standard] at h
  change physPlusRw (execSyscall s) = physPlusRw s at h
  rwa [execSyscall_brk s hx8] at h

end CaseStudies.AlloyRlp.Proofs.Raw
