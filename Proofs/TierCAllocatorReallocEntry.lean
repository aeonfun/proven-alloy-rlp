module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocRead
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocNullPath

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual non-null realloc prologue through all five saved-register pairs,
request ceiling and alignment checks. Caller ownership remains a separating
frame. The physical capacity and permissions are preserved exactly. -/
theorem realloc_enter [RlpTierCHeapPlaced]
    (s0 : State) (p newSize : BitVec 64)
    (hp : p ≠ 0#64) (ha : 16 ∣ p.toNat)
    (hn : newSize.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tierCReallocPl31.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = p) (h1 : s0.readReg64 .x1 = newSize) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 0x3c#64) s0 (stackFrame s0 800)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 80#64 ∧ sf.spAligned = true ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        ReallocUntouchedCS s0 sf ∧
        sf.readReg64 .x19 = p ∧ sf.readReg64 .x21 = newSize)
        (ReallocSavedLo s0 (s0.sp - 80#64) ∗ ReallocSavedHi s0 (s0.sp - 80#64) ∗
          stackFrameAt (s0.sp - 80#64) 720)) := by
  have hspmask : s0.sp &&& 15#64 = 0#64 := of_decide_eq_true hsp
  have hspal : (s0.sp - 80#64) &&& 15#64 = 0#64 := sp_sub80_align16 hspmask
  apply SepWP.weaken_pre (stackFrame800_entails_exists_cells s0)
  repeat' (apply SepWP.exists_elim; intro)
  simp only [Reg.x0, Reg.x1] at h0 h1
  wp_stp64_perm m1 hm1
  wp_step
  wp_stp64_perm m2 hm2
  wp_steps 2
  wp_if hz
  · exact absurd hz hp
  · wp_stp64_perm m3 hm3
    wp_steps 5
    wp_if hhi
    · exfalso; exact ((ult_maxAllocBv_iff newSize).mp hhi) hn
    · wp_stp64_perm m4 hm4
      wp_step
      wp_stp64_perm m5 hm5
      wp_step
      wp_if hna
      · exact absurd (align16_and15_eq_zero ha) hna
      · apply SepWP.done
        · simp only [arm64_norm]
        · exact hrun
        · refine ⟨⟨by simp only [arm64_norm], ?_,
            hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), rfl, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            ⟨by simp only [arm64_norm], by simp only [arm64_norm],
              by simp only [arm64_norm, calleeSavedVRegs]⟩,
            by simp only [arm64_norm, h0], by simp only [arm64_norm, h1]⟩, ?_⟩
          · simpa only [State.spAligned, arm64_norm, beq_iff_eq] using hspal
          · unfold ReallocSavedLo ReallocSavedHi
            sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
