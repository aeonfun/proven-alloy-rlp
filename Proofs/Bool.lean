module

public import CaseStudies.AlloyRlp.Proofs.U8Slow
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def boolDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpData.drop 1).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpMultiLib.patchedData mpl d))

theorem bool_data (mpl : MultiPlacement) :
    alloyRlpMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool")
        alloyRlpPlacedData0 ∗ boolDataFrame mpl := by
  rfl

@[simp, arm64_norm, wp_norm] theorem bool_table_address [RlpPlaced] :
    rlpPl11.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem bool_table_length : alloyRlpPlacedData0.length = 80 := by decide

arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem u8fallback_cross [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC11.rebase rlpPl11.base (fun _ => none)) rlpPl4.base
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

theorem bool_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC11.rebase rlpPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bool")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (boolDecodeSpec rlpMpl [] initial)) := by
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
  have ht : rlpPl11.base + 108#64 +
      (rlpPl11.ρ "alloy_rlp::decode::decode_integer_slow::<1>" - rlpPl11.base - 108#64) =
        rlpPl4.base := by
    have ha : rlpPl11.ρ "alloy_rlp::decode::decode_integer_slow::<1>" = rlpPl4.base :=
      u8Slow_address 11
    rw [ha]; bv_lin
  simp only [ht]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_conv_pre => rw [memRegion_split (a.sp - 56#64) 16 8 (by decide)]
  have hf : U8Fallback [] := trivial
  wp_call (u8fallback_cross []) (a.input, a.sp - 72#64, a.sp - 56#64)
  wp_conv_pre => rw [bool_data]
  have htable := bool_table_length
  wp_steps
  wp_step
  wp_step
  wp_steps
  simp only [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
    DecodeError.code, RlpError.code]
  rw [← outputWords_fourWords]
  simp only [outputWords, scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj, bool_data]
  wp_done

theorem bool_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    boolFields (first :: tail) =
      if first = 0 then (0, 0, 0, 3)
      else if first.toNat = 1 then (1, 0, 1, 0) else (0, 0, 0, 12) := by
  have hv : first.toBitVec.toNat = first.toNat := rfl
  by_cases hz : first = 0
  · subst first
    simp [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
      DecodeError.code, RlpError.code]
  · have hn : first.toNat ≠ 0 := by
      intro h; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
      change first.toBitVec = 0#8
      bv_arith
    by_cases hone : first.toNat = 1
    all_goals simp [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
      DecodeError.code, bigEndian, hp, hz, hn, hone]

theorem bool_80_fields (tail : List UInt8) :
    boolFields (128 :: tail) = (0, 0, 1, 0) := by
  simp [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
    bigEndian, explicitHeader]

theorem bool_81_fields (second : UInt8) (tail : List UInt8) :
    boolFields (129 :: second :: tail) =
      (0, 0, 0, if second.toNat < 128 then 2 else 12) := by
  by_cases hp : second.toNat < 128
  · simp [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
      DecodeError.code, RlpError.code, hp]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    have hn : second.toNat ≠ 0 ∧ second.toNat ≠ 1 := by omega
    simp [boolFields, decodeBool, decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.map, Except.bind, Bind.bind, scalarFields,
      DecodeError.code, bigEndian, explicitHeader, hp, hz, hn]

macro "bool_return " "using " model:ident : tactic =>
  `(tactic| (
    simp only [$model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, bool_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_done))

theorem bool_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = [])) :
    let prog := rlpPC11.rebase rlpPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bool")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (boolDecodeSpec rlpMpl (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hfastAll : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = []) := ⟨h, hfast⟩
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (boolFields (first :: tail))).length by assumption).trans (fourWords_length _)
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
    have hm := bool_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      bool_return using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      by_cases hone : first.toNat = 1
      · have honeBV : BitVec.zeroExtend 64 first.toBitVec = 1#64 := by bv_arith
        simp only [hone, ↓reduceIte] at hm
        wp_steps
        bool_return using hm
      · have hne : (BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) != 1#32) = true := by bv_arith
        simp only [hone, ↓reduceIte] at hm
        wp_steps
        bool_return using hm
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
      have hm := bool_80_fields tail
      bool_return using hm
    · by_cases h81 : first.toNat = 129
      · have he : first = 129 := by
          apply UInt8.eq_iff_toBitVec_eq.mpr
          change first.toBitVec = 129#8
          bv_arith
        subst first
        wp_steps
        cases tail with
        | nil =>
          exact False.elim (hfastAll.2 ⟨rfl, rfl⟩)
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
            have hm := bool_81_fields second rest
            simp only [hs, ↓reduceIte] at hm
            bool_return using hm
          · have hsb : second.toBitVec.getLsbD 7 = true := by
              rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
              exact decide_eq_true (by omega)
            simp only [hsb, beq_self_eq_true, ↓reduceIte]
            have hsv : second.toBitVec.toNat = second.toNat := rfl
            have hsu : second.toNat < 256 := second.toBitVec.isLt
            have hne : (BitVec.truncate 32 (BitVec.zeroExtend 64 second.toBitVec) != 1#32) = true := by bv_arith
            wp_steps
            have hm := bool_81_fields second rest
            simp only [hs, ↓reduceIte] at hm
            bool_return using hm
      · have hlarge : 130 ≤ first.toNat := by omega
        omega

end CaseStudies.AlloyRlp.Proofs
