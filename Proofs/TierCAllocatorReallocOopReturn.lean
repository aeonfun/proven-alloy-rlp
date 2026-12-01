module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual post-free realloc restores, return-value move, remaining restores
and RET. The complete 800-byte scratch and every framed heap resource return. -/
theorem realloc_oop_return [RlpTierCHeapPlaced]
    (entry s : State) (data : BitVec 64) (Rest : SepProp)
    (hpc : s.pc = tierCReallocPl31.base + 652#64) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 80#64) (hal : s.spAligned = true)
    (hal0 : entry.sp &&& 15#64 = 0#64)
    (h20 : s.readReg64 .x20 = data) (hcs : ReallocUntouchedCS entry s) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗ Rest)
      (fun sf Q => sf.physMemAvail = s.physMemAvail ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        MallocngProcPreserved s sf ∧ sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .x0 = data ∧ (Q ⊢ stackFrame entry 800 ∗ Rest)) := by
  unfold ReallocSavedHi
  wp_steps 2
  change SepWP _ _ _
    (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64) 720 ∗ Rest) _ _
  apply SepWP.weaken_pre (sepConj_mono_right
    (sepConj_mono_left (reallocSavedHi_entails_memRegions entry (entry.sp - 80#64))))
  refine SepWP.mono (realloc_epilogue_ok rfl
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [arm64_norm] using hsp)
    (by simpa only [State.spAligned, arm64_norm] using hal) hal0
    (by simpa only [arm64_norm] using h20)
    (by simp [arm64_norm]) (by simp [arm64_norm])
    (by simp [arm64_norm]) (by simp [arm64_norm])
    (by simpa only [ReallocUntouchedCS, arm64_norm] using hcs)) ?_
  rintro sf Q _ _ ⟨hphysf, hmemf, hbrkf, hprocf, hspf, hcsf, h0f, hQ⟩
  exact ⟨hphysf, hmemf, hbrkf, hprocf, hspf, hcsf, h0f, hQ⟩

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
