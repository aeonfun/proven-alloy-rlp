module

public import CaseStudies.AlloyRlp.Proofs.ListLengthPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem listLength_loop [RlpPlaced] (vs : List (BitVec 64)) (acc : Nat)
    (hne : vs ≠ []) (hb : 8 * vs.length < 2^64)
    (htotal : acc + u64PayloadLength vs < 2^64) :
    subroutine_ok (rlpPC36.rebase rlpPl36.base (fun _ => none)) (rlpPl36.base + 16#64)
      (listLengthLoopSpec vs acc) := by
  induction vs generalizing acc with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    wp_init
    have hx0 : s0.readReg64 .x0 = a := by assumption
    have hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc := by assumption
    have hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 (8 * (v :: vs).length) := by assumption
    have hx10 : s0.readReg64 .x10 = 9#64 := by assumption
    have hsum : acc + u64PayloadLength (v :: vs) =
        (acc + u64Length v.toNat) + u64PayloadLength vs := by
      rw [u64PayloadLength_cons]; omega
    wp_conv_pre => rw [u64Slice_cons_ro]
    by_cases ht : vs = []
    · subst vs
      have hv : (BitVec.ofNat 64 (u64Length v.toNat) + BitVec.ofNat 64 acc).toNat =
          acc + u64Length v.toNat := by
        simp only [u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero] at htotal
        bv_arith
      simp only [List.length_cons, List.length_nil] at hx9
      simp only [u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero,
        u64Slice, List.map_nil, List.flatten_nil, pointsToBytesRO_nil, sepConj_emp]
      wp_steps
      wp_done
    · have hbt : 8 * vs.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have htot : (acc + u64Length v.toNat) + u64PayloadLength vs < 2^64 := by omega
      have hcount : BitVec.ofNat 64 (8 * (v :: vs).length) - 8#64 =
          BitVec.ofNat 64 (8 * vs.length) := by
        simp only [List.length_cons]; bv_arith
      have hnz : BitVec.ofNat 64 (8 * vs.length) ≠ 0#64 := by
        have hp : 0 < vs.length := List.length_pos_iff.mpr ht
        bv_arith
      wp_steps 8
      wp_call (ih (acc + u64Length v.toNat) ht hbt htot) (a + 8#64)
      simp only [hsum]
      rw [u64Slice_cons_ro]
      wp_done

end CaseStudies.AlloyRlp.Proofs
