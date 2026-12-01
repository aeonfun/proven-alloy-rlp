module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorRetirementCover

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original post-munmap errno store, branch to the common return, all saved
register restores and RET. The caller's saved errno value is restored by the
actual store; every heap resource remains available as a separating frame. -/
theorem free_retired_return [RlpTierCHeapPlaced]
    (s0 s : State) (w5 errnoPtr : BitVec 64) (errnoBefore errnoAfter : BitVec 32) (Rest : SepProp)
    (hpc : s.pc = tierCFreePl24.base + 752#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h19 : s.readReg32 .x19 = errnoBefore) (h21 : s.readReg64 .x21 = errnoPtr)
    (hcs : CalleeSaved22_28 s0 s) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      ((errnoPtr ↦₃₂ errnoAfter) ∗ Rest ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s.mem.perm ∧ sf.brk = s.brk ∧
        MallocngProcPreserved s sf ∧
        (Q ⊢ (errnoPtr ↦₃₂ errnoBefore) ∗ Rest ∗ stackFrame s0 272)) := by
  simp only [Reg.x19, Reg.x21] at h19 h21
  wp_str32_perm m hm
  wp_step
  apply SepWP.weaken_pre (P' := ((errnoPtr ↦₃₂ errnoBefore) ∗ Rest) ∗
    stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5) (by sep_entail)
  refine SepWP.mono (libcFree_epilogue_ok rfl s0.sp w5
    ((errnoPtr ↦₃₂ errnoBefore) ∗ Rest) s0
    ((s.setMem m).setPC (tierCFreePl24.base + 640#64)) rfl hrun
    (by simpa only [arm64_norm] using hsp) rfl hal0
    (by simpa only [CalleeSaved22_28, arm64_norm] using hcs)) ?_
  rintro sf Q _ _ ⟨hQ, hphysf, hmemf, hbrkf, hprocf, hspf, hcsf⟩
  refine ⟨hspf, hcsf, hphysf,
    (congrArg Memory.perm hmemf).trans hm, hbrkf, hprocf, ?_⟩
  rw [stackFrameAt_eq_memRegion s0.sp 272] at hQ
  apply Entails.trans hQ
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
