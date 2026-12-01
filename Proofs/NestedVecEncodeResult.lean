module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The five actual success-result stores, pending-pointer loads and cleanup
entry. The exact signed output capacity excludes the wrapper's error branch. -/
theorem pure_nestedVec_encode_result [RlpTierCHeapPlaced] (s0 : State)
    (out data copy : BitVec 64) (length size : Nat)
    (hb : length < 2^64) (hsize : size < 2^63)
    (hpc : s0.pc = nestedPl15.base + 1068#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 size)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if length = 0 then 1180#64 else 1160#64)) s0
      (memRegion out 40 ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 56#64) ↦₆₄ data))
      (sepPost (fun sf => sf.readReg64 .x20 = copy ∧ sf.readReg64 .x22 = 0#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 size ∧
        (length ≠ 0 → sf.readReg64 .x19 = copy + 8#64) ∧ nestedEncodeWriteStable s0 sf)
        (pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 56#64) ↦₆₄ data))) := by
  have hnoterr : BitVec.ofNat 64 size + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp, Reg.x21, Reg.x23] at hfp hx21 hx23
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodeWriteStable MallocngProcPreserved
  by_cases hz : length = 0
  · subst length
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    wp_steps
    rw [heap_record_success]
    wp_done
  · have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
    simp only [hz, ne_eq, not_false_eq_true, true_implies, ↓reduceIte]
    wp_steps
    rw [heap_record_success]
    wp_done

end CaseStudies.AlloyRlp.Proofs
