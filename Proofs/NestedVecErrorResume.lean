module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildCall
public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers retained while the outer decoder frees erroneous prefixes.
The cursor and remaining-count registers deliberately change in this loop. -/
def nestedDecodeCleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Actual Rust error-discriminant/ordinal extraction after the child BL.
The original outer pointer and initialized count are loaded for cleanup;
zero accepted children bypass the child-free loop. -/
theorem pure_nestedVec_child_error_resume [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (count index : Nat) (hi : index < 10) (hb : count < 2^64)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if count = 0 then 276#64 else 508#64)) s0
      (nestedChildErr (s0.sp + 48#64) (BitVec.ofNat 64 index) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 count))
      (sepPost (fun sf => sf.readReg64 .x20 = data ∧ sf.readReg64 .x24 = BitVec.ofNat 64 count ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 index ∧
        (count ≠ 0 → sf.readReg64 .x21 = data + 8#64) ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf)
        (nestedChildErr (s0.sp + 48#64) (BitVec.ofNat 64 index) ∗
          ((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 count))) := by
  have hsentinel : BitVec.ofNat 64 index + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp] at hfp
  unfold nestedChildErr MallocngProcPreserved
  by_cases hz : count = 0
  · subst count
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 count ≠ 0#64 := by bv_arith
    simp only [hz, ↓reduceIte]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
