module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeSecondLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Successful real output malloc return initializes the actual RawVec and
saves the pending HeapOut pointer before the complete second length pass. -/
theorem pure_nestedVec_encode_output_return [RlpTierCHeapPlaced] (s0 : State)
    (data copy out : BitVec 64) (length capacity : Nat)
    (hb : length < 2^64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if length = 0 then 420#64 else 336#64)) s0
      (memRegion (s0.sp + 8#64) 8 ∗ memRegion (s0.sp + 48#64) 24)
      (sepPost (fun sf => sf.readReg64 .x8 = 0#64 ∧
        (length ≠ 0 → sf.readReg64 .x9 = 1#64 ∧ sf.readReg64 .x10 = 9#64 ∧
          sf.readReg64 .x11 = copy) ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = copy ∧
        nestedEncodePassStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ out) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 56#64) ↦₆₄ data) ∗ ((s0.sp + 64#64) ↦₆₄ 0#64))) := by
  simp only [Reg.fp, Reg.x0, Reg.x19, Reg.x21, Reg.x23, Reg.x25] at hfp hx0 hx19 hx21 hx23 hx25
  wp_conv_pre => rw [memRegion_split (s0.sp + 48#64) 8 16 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64) 8 8 (by decide)]
  wp_conv_pre => simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodePassStable nestedEncodeHighStable MallocngProcPreserved
  by_cases hz : length = 0
  · subst length
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
    simp only [hz, ↓reduceIte, ne_eq, not_false_eq_true, true_implies]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
