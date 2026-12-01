module

public import CaseStudies.AlloyRlp.Proofs.NonZeroSlow
public import CaseStudies.AlloyRlp.Proofs.NonZeroModel
public import CaseStudies.AlloyRlp.Proofs.U64Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

macro "nz_return " "using " model:ident : tactic =>
  `(tactic| (
    have hvalueBound := nonZeroScalarValue_lt $model:ident
    dsimp only [nonZeroScalarValue] at hvalueBound
    have hnzFields := nonZeroFields_of_scalar $model:ident
    try simp only [byte_zext, BitVec.or_zero, fold_byte_nat,
      scalar_consumed, u16_consumed_two, u16_consumed_three,
      u32_consumed_four, u32_consumed_five, u64_consumed_6, u64_consumed_7,
      u64_consumed_8, u64_consumed_9,
      u64_wide_1, u64_wide_2, u64_wide_3, u64_wide_4,
      u64_wide_5, u64_wide_6, u64_wide_7, u64_wide_8]
    by_cases hvalueZero : BitVec.ofNat 64 (nonZeroScalarValue $model:ident) = 0#64
    all_goals dsimp only [nonZeroScalarValue] at hvalueZero
    all_goals try (exfalso; bv_arith)
    all_goals
      simp only [hnzFields, hvalueZero, Nat.reduceEqDiff, and_false, false_and,
        true_and, and_true, ↓reduceIte]
      rw [← outputWords_fourWords]
      simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, nz_data]
      wp_steps
      repeat' (wp_step; wp_steps)
      wp_conv_pre => try simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
      wp_conv_pre => try simp only [scalar_consumed, u16_consumed_two, u16_consumed_three,
        u32_consumed_four, u32_consumed_five, u64_consumed_6, u64_consumed_7, u64_consumed_8, u64_consumed_9,
        u64_wide_1, u64_wide_2, u64_wide_3, u64_wide_4, u64_wide_5, u64_wide_6, u64_wide_7, u64_wide_8]
      wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
        pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
      wp_done))
theorem nz_literal [NonZeroPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 8 (first :: tail)) (hp : first.toNat < 128) :
    let prog := nzPC1.rebase nzPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_nonzero_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded nzMpl
        (nonZeroDecodeSpec nzMpl (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hsmall : first.toNat ≤ 136 := by
    apply Nat.le_of_not_gt
    intro ht
    exact hfast (Or.inl ht)
  have hfit (hlo : 129 ≤ first.toNat) : first.toNat - 128 ≤ tail.length := by
    apply Nat.le_of_not_gt
    intro ht
    exact hfast (Or.inr ⟨hlo, hsmall, ht⟩)
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 := by assumption
  have hbound : (first :: tail).length < 2^64 := by omega
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_steps
  have hb : first.toBitVec.getLsbD 7 = false := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_false (by omega)
  try simp only [hb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  wp_steps
  have hm := u64_literal_fields first tail hp
  by_cases hz : first = 0
  · subst first
    simp only [↓reduceIte] at hm
    wp_steps
    nz_return using hm
  · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
      intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
      change first.toBitVec = 0#8
      bv_arith
    simp only [hz, ↓reduceIte] at hm
    wp_steps
    nz_return using hm

end CaseStudies.AlloyRlp.Proofs
