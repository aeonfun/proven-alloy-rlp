module

public import CaseStudies.AlloyRlp.Proofs.U16Slow
public import CaseStudies.AlloyRlp.Proofs.U16Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

macro "u16_return " "using " model:ident : tactic =>
  `(tactic| (
    simp only [$model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => try simp only [byte_zext]
    wp_conv_pre => try simp only [u16_loop_byte, u16_wide_byte, u16_wide_pair,
      u16_consumed_two, u16_consumed_three]
    wp_done))
theorem u16_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 2 (first :: tail)) :
    let prog := rlpPC15.rebase rlpPl15.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u16")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU16 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hsmall : first.toNat ≤ 130 := by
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
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU16 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
  by_cases hp : first.toNat < 128
  · have hb : first.toBitVec.getLsbD 7 = false := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_false (by omega)
    simp only [hb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    wp_steps
    have hm := u16_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      u16_return using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      u16_return using hm
  · have hb : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 := by omega
    rcases hcases with h80 | h81 | h82
    · have he : first = 128 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 128#8
        bv_arith
      subst first
      wp_steps
      have hm := u16_80_fields tail
      u16_return using hm
    · have he : first = 129 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 129#8
        bv_arith
      subst first
      have htail : 1 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons second rest =>
        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
        have hlen2 : 2 ≤ (129 :: second :: rest : List UInt8).length := by simp
        have hfits : (BitVec.ofNat 64 (129 :: second :: rest : List UInt8).length).ule 1#64 = false := by bv_arith
        simp only [show BitVec.zeroExtend 64 (UInt8.toBitVec 129) = 129#64 from rfl]
        wp_steps
        have hsv : second.toBitVec.toNat = second.toNat := rfl
        by_cases hs : second.toNat < 128
        · have hsb : second.toBitVec.getLsbD 7 = false := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_false (by omega)
          try simp only [hsb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          wp_steps
          have hm := u16_81_fields second rest
          simp only [hs, ↓reduceIte] at hm
          u16_return using hm
        · have hsb : second.toBitVec.getLsbD 7 = true := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_true (by omega)
          try simp only [hsb, beq_self_eq_true, ↓reduceIte]
          cases rest with
          | nil =>
            simp only [List.length_cons, List.length_nil]
            wp_steps
            have hm := u16_81_fields second []
            simp only [hs, ↓reduceIte] at hm
            u16_return using hm
          | cons third rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
            have hlen3 : 3 ≤ (129 :: second :: third :: rest : List UInt8).length := by simp
            have hwide : (2#64).ult (BitVec.ofNat 64 (129 :: second :: third :: rest : List UInt8).length) = true := by bv_arith
            wp_steps
            have hm := u16_81_fields second (third :: rest)
            simp only [hs, ↓reduceIte] at hm
            u16_return using hm
    · have he : first = 130 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 130#8
        bv_arith
      subst first
      have htail : 2 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons second rest =>
        cases rest with
        | nil => simp at htail
        | cons third rest =>
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
          have hlen3 : 3 ≤ (130 :: second :: third :: rest : List UInt8).length := by simp
          have hfitBV : (2#64).ult (BitVec.ofNat 64 (130 :: second :: third :: rest : List UInt8).length) = true := by bv_arith
          have hfits : (BitVec.ofNat 64 (130 :: second :: third :: rest : List UInt8).length).ule 2#64 = false := by bv_arith
          simp only [show BitVec.zeroExtend 64 (UInt8.toBitVec 130) = 130#64 from rfl]
          wp_steps
          by_cases hz : second = 0
          · subst second
            wp_steps
            have hm := u16_82_fields 0 third rest
            simp only [↓reduceIte] at hm
            u16_return using hm
          · have hnz : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec)) ≠ 0#64 := by
              intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
              change second.toBitVec = 0#8
              bv_bits
            wp_steps
            have hm := u16_82_fields second third rest
            simp only [hz, ↓reduceIte] at hm
            u16_return using hm

end CaseStudies.AlloyRlp.Proofs
