module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFreeRequest

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact overlapping compiler moves from the scalar Result payload to the
child's error scratch. Only their owned bytes, not invented values, are used. -/
def nestedChildErrorScratch (scratch slow : List (BitVec 8)) : List (BitVec 8) :=
  ByteSlice.write64 (ByteSlice.write64 scratch 0 (ByteSlice.readLE slow 1 8))
    7 (ByteSlice.readLE slow 8 8)

theorem nestedChildErrorScratch_length (scratch slow : List (BitVec 8))
    (hs : scratch.length = 15) : (nestedChildErrorScratch scratch slow).length = 15 := by
  unfold nestedChildErrorScratch
  have hfirst : (ByteSlice.write64 scratch 0 (ByteSlice.readLE slow 1 8)).length = 15 := by
    rw [ByteSlice.write64_length _ _ _ (by omega), hs]
  rw [ByteSlice.write64_length _ _ _ (by omega), hfirst]

/-- Actual slow-error dispatch, including both unaligned eight-byte reads,
both overlapping scratch stores, error ordinal and restoration of sret x0. -/
theorem pure_nestedChild_fallback_result [RlpTierCHeapPlaced] (s0 : State)
    (scratch slow : List (BitVec 8)) (hs : scratch.length = 15) (hl : slow.length = 16)
    (hpc : s0.pc = nestedChildPl10.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 740#64) s0
      (pointsToBytes (s0.sp + 40#64) scratch ∗ pointsToBytes (s0.sp + 64#64) slow)
      (sepPost (fun sf => sf.readReg64 .x19 = s0.readReg64 .x8 ∧
          sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildCleanupStable s0 sf)
        (pointsToBytes (s0.sp + 40#64) (nestedChildErrorScratch scratch slow) ∗
          pointsToBytes (s0.sp + 64#64) slow)) := by
  simp only [Reg.fp] at hfp
  unfold nestedChildErrorScratch nestedChildCleanupStable MallocngProcPreserved
  wp_steps
  repeat' (first | wp_done | (wp_step; wp_steps))

end CaseStudies.AlloyRlp.Proofs
