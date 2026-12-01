module

public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual slow-error scratch moves preserve ownership for arbitrary
initial scratch bytes. No values in the unused Result payload are specified. -/
theorem pure_nestedChild_fallback_owned [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedChildPl10.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 740#64) s0
      (memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 64#64) 16)
      (sepPost (fun sf => sf.readReg64 .x19 = s0.readReg64 .x8 ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildCleanupStable s0 sf)
        (memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 64#64) 16)) := by
  simp only [Reg.fp] at hfp
  wp_conv_pre =>
    rw [memRegion_eq_exists_bytes (s0.sp + 40#64) 16 (by decide),
      memRegion_eq_exists_bytes (s0.sp + 64#64) 16 (by decide)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro slow
  apply SepWP.exists_elim
  intro scratch
  wp_conv_pre =>
    rw [show ((⌜scratch.length = 16⌝ ∗ pointsToBytes (s0.sp + 40#64) scratch) ∗
      ⌜slow.length = 16⌝ ∗ pointsToBytes (s0.sp + 64#64) slow) =
      (⌜scratch.length = 16⌝ ∗ ⌜slow.length = 16⌝ ∗
        pointsToBytes (s0.sp + 40#64) scratch ∗ pointsToBytes (s0.sp + 64#64) slow) from by ac_rfl]
  apply SepWP.pure_elim
  intro hscratch
  apply SepWP.pure_elim
  intro hslow
  unfold nestedChildCleanupStable MallocngProcPreserved
  wp_steps 7
  let copied := nestedChildErrorScratch scratch slow
  have hfirst : (ByteSlice.write64 scratch 0 (ByteSlice.readLE slow 1 8)).length = 16 := by
    rw [ByteSlice.write64_length _ _ _ (by omega), hscratch]
  have hcopied : copied.length = 16 := by
    unfold copied nestedChildErrorScratch
    rw [ByteSlice.write64_length _ _ _ (by omega), hfirst]
  have hforget : pointsToBytes (s0.sp + 40#64) copied ⊢ memRegion (s0.sp + 40#64) 16 := by
    simpa only [hcopied] using pointsToBytes_entails_memRegion (s0.sp + 40#64) copied
  have hforgetSlow : pointsToBytes (s0.sp + 64#64) slow ⊢ memRegion (s0.sp + 64#64) 16 := by
    simpa only [hslow] using pointsToBytes_entails_memRegion (s0.sp + 64#64) slow
  refine SepWP.weaken_pre (sepConj_mono hforget hforgetSlow) ?_
  wp_done

end CaseStudies.AlloyRlp.Proofs
