module

public import CaseStudies.AlloyRlp.Proofs.ListEncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem listEncode_sum [RlpPlaced] (first : Bool) (vs : List (BitVec 64))
    (acc : Nat) (p : BitVec 64) (s0 : State)
    (hne : vs ≠ []) (hb : 8 * vs.length < 2^64)
    (hpc : s0.pc = rlpPl22.base + (if first then 56#64 else 136#64))
    (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc)
    (hx9 : s0.readReg64 .x9 = 9#64)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 (8 * vs.length))
    (hx11 : s0.readReg64 .x11 = p) :
    SepWP (rlpPC22.rebase rlpPl22.base (fun _ => none))
      (rlpPl22.base + (if first then 88#64 else 168#64)) s0
      (pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (acc + u64PayloadLength vs) ∧
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
        CalleeSavedPreserved s0 sf ∧ NonHeapProcPreserved s0 sf)
        (pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec))) := by
  induction vs generalizing acc p s0 with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    wp_conv_pre => rw [u64Slice_cons_ro]
    cases first
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hpc ⊢
      simp only [Reg.x8, Reg.x9, Reg.x10, Reg.x11] at hx8 hx9 hx10 hx11
      by_cases ht : vs = []
      · subst vs
        simp only [u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero]
        rw [u64Slice_cons_ro]
        wp_step
        wp_steps
        wp_done
      · have hbt : 8 * vs.length < 2^64 := by simp only [List.length_cons] at hb; omega
        have hcount : BitVec.ofNat 64 (8 * (v :: vs).length) - 8#64 =
            BitVec.ofNat 64 (8 * vs.length) := by
          simp only [List.length_cons]; bv_arith
        have hnz : BitVec.ofNat 64 (8 * vs.length) ≠ 0#64 := by
          have hp : 0 < vs.length := List.length_pos_iff.mpr ht
          bv_arith
        have hguard : (BitVec.ofNat 64 (8 * (v :: vs).length) != 8#64) = true := by
          simp only [List.length_cons] at hb ⊢
          bv_arith
        wp_step
        wp_steps 7
        refine SepWP.done_sepPost
          (ih (acc + u64Length v.toNat) (p + 8#64) _
            ht hbt (by simp [wp_norm, arm64_norm]) (by wp_norm_lhs)
            (by simp [wp_norm, arm64_norm, BitVec.ofNat_add, BitVec.add_comm])
            (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs))
          (F := pointsTo64RO p v) (by sep_frame) ?_ ?_
        · intro sf _ _ hsf
          rcases hsf with ⟨hsum, hout, hsp, hlr, hcs, hproc⟩
          split_callee_saved hcs
          simp only [NonHeapProcPreserved] at hproc ⊢
          rcases hproc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
          simp only [u64PayloadLength_cons, ← Nat.add_assoc]
          repeat' constructor
          all_goals first | (wp_norm_lhs; bv_arith) | assumption
        · rw [u64Slice_cons_ro]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
