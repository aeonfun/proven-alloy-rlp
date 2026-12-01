module

public import CaseStudies.AlloyRlp.Proofs.U8Placed
public import CaseStudies.AlloyRlp.Proofs.U8Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false
theorem u8fallback_cross18 [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC18.rebase rlpPl18.base (fun _ => none)) rlpPl4.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u8FallbackSpec bytes)) := by
  have h := u8fallback_ok bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 4) rlpPl4.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u8FallbackSpec bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

theorem u8_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC18.rebase rlpPl18.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u8")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU8 [] initial)) := by
  dsimp only
  wp_entry
  have hx0 := h_2 (.x0, a.input) (by simp [decoderArgs])
  have hx1 := h_2 (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := h_2 (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 := h_1.trans (fourWords_length _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes]
  wp_cut_codeLoaded
  wp_steps
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_steps
  have ht : rlpPl18.base + 108#64 +
      (rlpPl18.ρ "alloy_rlp::decode::decode_integer_slow::<1>" - rlpPl18.base - 108#64) =
        rlpPl4.base := by
    have ha : rlpPl18.ρ "alloy_rlp::decode::decode_integer_slow::<1>" = rlpPl4.base :=
      u8Slow_address 18
    rw [ha]; bv_lin
  simp only [ht]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_conv_pre => rw [memRegion_split (a.sp - 56#64) 16 8 (by decide)]
  have hf : U8Fallback [] := trivial
  wp_call (u8fallback_cross18 []) (a.input, a.sp - 72#64, a.sp - 56#64)
  wp_conv_pre => rw [u8_data]
  have htable := u8_table_length
  wp_steps
  wp_step
  wp_step
  wp_steps
  simp only [decodeU8, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields,
    DecodeError.code, RlpError.code]
  rw [← outputWords_fourWords]
  simp only [outputWords, scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj, u8_data]
  wp_done

macro "u8_return " "using " model:ident : tactic =>
  `(tactic| (
    simp only [$model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => try simp only [byte_zext]
    wp_done))
theorem u8_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = [])) :
    let prog := rlpPC18.rebase rlpPl18.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u8")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU8 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hfastAll : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = []) := ⟨h, hfast⟩
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU8 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
    have hm := u8_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      u8_return using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      u8_return using hm
  · have hb : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    by_cases h80 : first.toNat = 128
    · have he : first = 128 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 128#8
        bv_arith
      subst first
      wp_steps
      have hm := u8_80_fields tail
      u8_return using hm
    · by_cases h81 : first.toNat = 129
      · have he : first = 129 := by
          apply UInt8.eq_iff_toBitVec_eq.mpr
          change first.toBitVec = 129#8
          bv_arith
        subst first
        wp_steps
        cases tail with
        | nil => exact False.elim (hfastAll.2 ⟨rfl, rfl⟩)
        | cons second rest =>
          have htwo : BitVec.ofNat 64 (129 :: second :: rest : List UInt8).length ≠ 1#64 := by
            have hlen2 : 2 ≤ (129 :: second :: rest : List UInt8).length := by simp
            bv_arith
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
          wp_steps
          have hsv : second.toBitVec.toNat = second.toNat := rfl
          by_cases hs : second.toNat < 128
          · have hsb : second.toBitVec.getLsbD 7 = false := by
              rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
              exact decide_eq_false (by omega)
            simp only [hsb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            wp_steps
            have hm := u8_81_fields second rest
            simp only [hs, ↓reduceIte] at hm
            u8_return using hm
          · have hsb : second.toBitVec.getLsbD 7 = true := by
              rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
              exact decide_eq_true (by omega)
            simp only [hsb, beq_self_eq_true, ↓reduceIte]
            wp_steps
            have hm := u8_81_fields second rest
            simp only [hs, ↓reduceIte] at hm
            u8_return using hm
      · have hlarge : 130 ≤ first.toNat := by omega
        omega

end CaseStudies.AlloyRlp.Proofs
