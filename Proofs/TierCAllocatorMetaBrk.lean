module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMprotect
public import CaseStudies.AlloyRlp.Proofs.HeapExecution

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMeta 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [284 → 292, 424 → 464]

/-- Actual first brk-growth setup: the body establishes the syscall number
itself and passes its computed end pointer. No caller syscall policy. -/
theorem tierCAllocatorVm_meta_brk_first_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCMetaPl25.base + 284#64) (hrun : s0.status = .Running) :
    SepWP (tierCMetaPC25.rebase tierCMetaPl25.base (fun _ => none))
      (tierCMetaPl25.base + 292#64) s0 emp
      (sepPost (fun sf => HeapAllocSvcState sf ∧
        sf.readReg64 .x0 = s0.readReg64 .x22 ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  wp_step; wp_step
  apply SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, hrun])
  constructor
  · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
      SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, MallocngProcPreserved,
      CalleeSavedPreserved, arm64_norm]
  · exact Entails.refl _

/-- The lazy-initialization query is the actual brk(0) SVC. -/
theorem tierCAllocatorVm_meta_brk_query_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running) :
    SepWP (tierCMetaPC25.rebase tierCMetaPl25.base (fun _ => none))
      (tierCMetaPl25.base + 432#64) s0 emp
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x0 = 0#64 ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  wp_step; wp_step
  apply SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, hrun])
  constructor
  · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
      SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, MallocngProcPreserved,
      CalleeSavedPreserved, arm64_norm]
  · exact Entails.refl _

/-- The actual query, page-rounding arithmetic, context store and second
brk-growth setup. The query preserves X8, so the second SVC is also SYS_BRK.
The exact wraparound arithmetic is retained for arbitrary initial brk. -/
theorem tierCAllocatorVm_meta_brk_query_toGrow [RlpTierCHeapPlaced] (s0 : State)
    (ctx old : BitVec 64)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running)
    (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = ctx) (hx24 : s0.readReg64 .x24 = 4096#64) :
    let aligned := s0.brk + ((0#64 - s0.brk) &&& 4095#64)
    SepWP (tierCMetaPC25.rebase tierCMetaPl25.base (fun _ => none))
      (tierCMetaPl25.base + 464#64) s0 ((ctx + 920#64) ↦₆₄ old)
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x8 = SYS_BRK ∧
        sf.readReg64 .x0 = aligned + 8192#64 ∧ sf.readReg64 .x22 = aligned + 8192#64 ∧
        sf.readReg64 .x1 = ctx ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf)
        ((ctx + 920#64) ↦₆₄ aligned)) := by
  dsimp only
  simp only [Reg.x1, Reg.x24] at hx1 hx24
  wp_step; wp_step
  refine SepWP.step_svc_brk_query (pc := tierCMetaPl25.base + 432#64) ?_ ?_ ?_ ?_ ?_ ?_ (hsvc := ?_)
  · wp_norm_lhs
  · simp [arm64_norm, hrun]
  · wp_close_fetch_cl
  · simp [arm64_norm]
  · simp [arm64_norm]
  · wp_step; wp_step; wp_step; wp_step
    wp_str64_cl m1 hm1 hcl0 hcl1
    wp_steps
    apply SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, hrun])
    constructor
    · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
        SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, MallocngProcPreserved,
        arm64_norm, hm1, hx1, BitVec.add_comm]
    · simpa only [BitVec.zero_sub, BitVec.add_comm] using (Entails.refl ((ctx + 920#64) ↦₆₄ ((-s0.brk &&& 4095#64) + s0.brk)))
  · rw [Program.evalInst_svc0]
    change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ (by simp [arm64_norm])

end CaseStudies.AlloyRlp.Proofs
