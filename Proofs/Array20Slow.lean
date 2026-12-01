module

public import CaseStudies.AlloyRlp.Proofs.Array20Placed
public import CaseStudies.AlloyRlp.Proofs.ArrayModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

macro "array20slow_output " m:ident : tactic =>
  `(tactic| (
    wp_conv_pre => rw [memRegion_split ($m).output 8 8 (by decide),
      memRegion_split ($m).output 1 7 (by decide), memRegion_one, memRegion_eight]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim; intro tag
    apply SepWP.exists_elim; intro ret))

macro "array20slow_done " "using " model:ident : tactic =>
  `(tactic| (
    simp only [arraySlowTag, $model:ident, headerErrorTag, ↓reduceIte]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    wp_done))

theorem array20slow_empty [RlpPlaced] :
    let prog := rlpPC1.rebase rlpPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_array_slow::<20>")
      (arrayFallbackSpec 20 []) := by
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  array20slow_output a
  wp_steps
  simp only [arraySlowTag, outputFields, decodeHeader, RlpError.code, headerErrorTag,
    show ¬(1 : Nat) = 0 by decide, ↓reduceIte]
  wp_done

theorem array20slow_cons [RlpPlaced] (first : UInt8) (tail : List UInt8) :
    let prog := rlpPC1.rebase rlpPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_array_slow::<20>")
      (arrayFallbackSpec 20 (first :: tail)) := by
  dsimp only
  wp_entry
  have hf : ArrayFallback 20 (first :: tail) := by assumption
  change first.toNat ≠ 148 ∨ tail.length < 20 at hf
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  wp_conv_pre => simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  array20slow_output a
  wp_steps
  by_cases hp : first.toNat < 128
  · have hbit : first.toBitVec.getLsbD 7 = false := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_false (by omega)
    wp_steps
    have hmodel : outputFields (first :: tail) = (0, 1, 0, 0) := by
      simp [outputFields, decodeHeader, hp]
    array20slow_done using hmodel
  · have hbit : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    wp_steps
    by_cases hs : first.toNat ≤ 183
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
      simp only [hbr, Bool.false_eq_true, ↓reduceIte]
      wp_steps
      have hsize : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
          BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
      simp only [hsize]
      by_cases hone : first.toNat - 128 = 1
      · simp only [hone]
        cases tail with
        | nil =>
          simp only [List.length_cons, List.length_nil]
          wp_steps
          have hmodel : outputFields [first] = (0, 0, 0, 1) := by
            simp [outputFields, decodeHeader, hp, hs, hone, explicitHeader, RlpError.code]
          array20slow_done using hmodel
        | cons second rest =>
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
          have hsv : second.toBitVec.toNat = second.toNat := rfl
          have hrem : BitVec.ofNat 64 (first :: second :: rest).length - 1#64 ≠ 0#64 := by
            simp only [List.length_cons] at *; bv_arith
          wp_steps
          by_cases hb : second.toNat < 128
          · have hbit2 : second.toBitVec.getLsbD 7 = false := by
              rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
              exact decide_eq_false (by omega)
            wp_steps
            have hmodel : outputFields (first :: second :: rest) = (0, 0, 0, 2) := by
              simp [outputFields, decodeHeader, hp, hs, hone, hb, RlpError.code]
            array20slow_done using hmodel
          · have hbit2 : second.toBitVec.getLsbD 7 = true := by
              rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
              exact decide_eq_true (by omega)
            wp_steps
            have hmodel : outputFields (first :: second :: rest) = (0, 1, 1, 0) := by
              simp [outputFields, decodeHeader, hp, hs, hone, hb, explicitHeader]
            array20slow_done using hmodel
      · have hne : (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) != 1#32) = true := by bv_arith
        simp only [hne, ↓reduceIte]
        by_cases hfit : 1 + (first.toNat - 128) ≤ (first :: tail).length
        · have hneq : first.toNat - 128 ≠ 20 := by
            have hlen : (first :: tail).length = tail.length + 1 := rfl
            omega
          have hneqBV : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 20#32 := by bv_arith
          have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (0, first.toNat - 128, 1, 0) := by
            simp only [outputFields, decodeHeader, hp, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, Bool.false_eq_true]
          array20slow_done using hmodel
        · have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (0, 0, 0, 1) := by
            simp only [outputFields, decodeHeader, hp, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, RlpError.code]
          array20slow_done using hmodel
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
      simp only [hbr, ↓reduceIte]
      wp_steps
      by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
      · have hlist : (200#32).ule (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by bv_bits
        simp only [hlist, ↓reduceIte]
        wp_steps
        have hsize : BitVec.zeroExtend 64 (first.toBitVec + 64#8) =
            BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
        simp only [hsize]
        by_cases hfit : 1 + (first.toNat - 192) ≤ (first :: tail).length
        · have hcmp : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
              (BitVec.ofNat 64 (first.toNat - 192)) = false := by bv_arith
          simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
          have hmodel : outputFields (first :: tail) = (1, first.toNat - 192, 1, 0) := by
            simp only [outputFields, decodeHeader, hp, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit]
          array20slow_done using hmodel
        · have hcmp : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
              (BitVec.ofNat 64 (first.toNat - 192)) = true := by bv_arith
          simp only [hcmp, ↓reduceIte]
          have hmodel : outputFields (first :: tail) = (0, 0, 0, 1) := by
            simp only [outputFields, decodeHeader, hp, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit, RlpError.code]
          array20slow_done using hmodel
      · have hlist : (200#32).ule (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
        simp only [hlist, Bool.false_eq_true, ↓reduceIte]
        wp_steps
        let width := first.toNat - (if 248 ≤ first.toNat then 247 else 183)
        have hw : 1 ≤ width ∧ width ≤ 8 := by
          dsimp [width]; split <;> omega
        have hsize :
            BitVec.zeroExtend 64
                (BitVec.zeroExtend 32 first.toBitVec -
                  if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then 4294967287#32
                  else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 width := by
          dsimp [width]
          by_cases hflag : 248 ≤ first.toNat
          · have ht : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
            simp only [ht, hflag, ↓reduceIte]; bv_bits
          · have ht : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
            simp only [ht, hflag, Bool.false_eq_true, ↓reduceIte]; bv_bits
        simp only [hsize]
        by_cases htrunc : tail.length < width
        · have hcmp : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
              (BitVec.ofNat 64 width) = true := by
            have hlen : (first :: tail).length = tail.length + 1 := rfl
            bv_arith
          wp_steps
          have ht : (tail.take width).length < width := by simp only [List.length_take]; omega
          dsimp only [width] at ht
          have hmodel : outputFields (first :: tail) = (0, 0, 0, 1) := by
            simp only [outputFields, decodeHeader, hp, hs, hl, ↓reduceIte, ht, RlpError.code]
          array20slow_done using hmodel
        · have hfield : width ≤ tail.length := by omega
          have hcmp : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
              (BitVec.ofNat 64 width) = false := by
            have hlen : (first :: tail).length = tail.length + 1 := rfl
            bv_arith
          have ht : ¬(tail.take width).length < width := by simp only [List.length_take]; omega
          cases tail with
          | nil => simp only [List.length_nil] at hfield; omega
          | cons d0 rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
            wp_steps
            by_cases hz : d0 = 0
            · subst d0
              wp_steps
              have hhead : ((0 :: rest : List UInt8).take width).head? = some 0 := by
                rw [List.take_cons (by omega)]; rfl
              dsimp only [width] at ht hhead
              have hmodel : outputFields (first :: 0 :: rest) = (0, 0, 0, 3) := by
                simp only [outputFields, decodeHeader, hp, hs, hl, ↓reduceIte, ht, hhead, RlpError.code]
              array20slow_done using hmodel
            · have hnz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
                intro he
                apply hz
                apply UInt8.eq_iff_toBitVec_eq.mpr
                change d0.toBitVec = 0#8
                bv_arith
              wp_steps
              have hhead : ((d0 :: rest).take width).head? ≠ some 0 := by
                rw [List.take_cons (by omega)]
                exact fun he => hz (Option.some.inj he)
              by_cases hw1 : width = 1
              · simp only [hw1]
                wp_steps
                simp only [byte_zext]
                have hbound : d0.toNat < 2^64 := by
                  have hu0 : d0.toNat < 256 := d0.toBitVec.isLt
                  omega
                have hmodel := long_fields first (d0 :: rest) width d0.toNat
                  (by omega) hl rfl hfield hhead (by rw [hw1]; simp [bigEndian]) hbound
                simp only [hw1] at hmodel
                by_cases hsmall : d0.toNat ≤ 55
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = false := by bv_arith
                  wp_steps
                  simp only [hsmall, ↓reduceIte] at hmodel
                  array20slow_done using hmodel
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = true := by bv_arith
                  by_cases hfit : 1 + 1 + d0.toNat ≤ (first :: d0 :: rest).length
                  · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: rest).length - 2#64).ult
                        (BitVec.ofNat 64 d0.toNat) = false := by bv_arith
                    wp_steps
                    simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    by_cases hflag : 248 ≤ first.toNat
                    · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                      wp_steps
                      array20slow_done using hmodel
                    · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                      wp_steps
                      array20slow_done using hmodel
                  · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: rest).length - 2#64).ult
                        (BitVec.ofNat 64 d0.toNat) = true := by bv_arith
                    wp_steps
                    simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    array20slow_done using hmodel
              · by_cases hw2 : width = 2
                · cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                  | cons d1 rest =>
                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                    simp only [hw2]
                    wp_steps
                    simp only [pair_length]
                    let payload := 256 * (d0.toNat) + d1.toNat
                    have hbound : payload < 2^64 := by
                      have hbnd := bigEndian_fits [d0, d1] (by simp)
                      simpa [bigEndian, payload] using hbnd
                    have hmodel := long_fields first (d0 :: d1 :: rest) width payload
                      (by omega) hl rfl hfield hhead
                      (by rw [hw2]; simp [bigEndian, payload]) hbound
                    simp only [hw2] at hmodel
                    have hlarge : ¬payload ≤ 55 := by
                      have hnonzero : d0.toNat ≠ 0 := by
                        intro hz0
                        apply hz
                        apply UInt8.eq_iff_toBitVec_eq.mpr
                        apply BitVec.eq_of_toNat_eq
                        exact hz0
                      dsimp [payload]; omega
                    have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                    by_cases hfit : 1 + 2 + payload ≤ (first :: d0 :: d1 :: rest).length
                    · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: rest).length - 3#64).ult
                          (BitVec.ofNat 64 payload) = false := by bv_arith
                      dsimp only [payload] at hcmpFit
                      try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                      wp_steps
                      simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      by_cases hflag : 248 ≤ first.toNat
                      · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                        wp_steps
                        array20slow_done using hmodel
                      · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                        wp_steps
                        array20slow_done using hmodel
                    · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: rest).length - 3#64).ult
                          (BitVec.ofNat 64 payload) = true := by bv_arith
                      dsimp only [payload] at hcmpFit
                      try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                      wp_steps
                      simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      array20slow_done using hmodel
                · wp_steps
                  have hbad :
                      (BitVec.zeroExtend 32 first.toBitVec ==
                        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then 247#32 else 183#32) =
                          false := by bv_bits
                  simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                  wp_steps 1
                  have hcases : width = 3 ∨ width = 4 ∨ width = 5 ∨ width = 6 ∨ width = 7 ∨ width = 8 := by omega
                  rcases hcases with hwid | hwid | hwid | hwid | hwid | hwid
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        simp only [hwid]
                        wp_steps
                        simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                        let payload := 256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat
                        have hbound : payload < 2^64 := by
                          have hbnd := bigEndian_fits [d0, d1, d2] (by simp)
                          simpa [bigEndian, payload] using hbnd
                        have hmodel := long_fields first (d0 :: d1 :: d2 :: rest) width payload
                          (by omega) hl rfl hfield hhead
                          (by rw [hwid]; simp [bigEndian, payload]) hbound
                        simp only [hwid] at hmodel
                        have hlarge : ¬payload ≤ 55 := by
                          have hnonzero : d0.toNat ≠ 0 := by
                            intro hz0
                            apply hz
                            apply UInt8.eq_iff_toBitVec_eq.mpr
                            apply BitVec.eq_of_toNat_eq
                            exact hz0
                          dsimp [payload]; omega
                        have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                        by_cases hfit : 1 + 3 + payload ≤ (first :: d0 :: d1 :: d2 :: rest).length
                        · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: rest).length - 4#64).ult
                              (BitVec.ofNat 64 payload) = false := by bv_arith
                          dsimp only [payload] at hcmpFit
                          try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                          wp_steps
                          simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          by_cases hflag : 248 ≤ first.toNat
                          · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                            wp_steps
                            array20slow_done using hmodel
                          · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                            wp_steps
                            array20slow_done using hmodel
                        · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: rest).length - 4#64).ult
                              (BitVec.ofNat 64 payload) = true := by bv_arith
                          dsimp only [payload] at hcmpFit
                          try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                          wp_steps
                          simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          array20slow_done using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          simp only [hwid]
                          wp_steps
                          simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                          let payload := 256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat
                          have hbound : payload < 2^64 := by
                            have hbnd := bigEndian_fits [d0, d1, d2, d3] (by simp)
                            simpa [bigEndian, payload] using hbnd
                          have hmodel := long_fields first (d0 :: d1 :: d2 :: d3 :: rest) width payload
                            (by omega) hl rfl hfield hhead
                            (by rw [hwid]; simp [bigEndian, payload]) hbound
                          simp only [hwid] at hmodel
                          have hlarge : ¬payload ≤ 55 := by
                            have hnonzero : d0.toNat ≠ 0 := by
                              intro hz0
                              apply hz
                              apply UInt8.eq_iff_toBitVec_eq.mpr
                              apply BitVec.eq_of_toNat_eq
                              exact hz0
                            dsimp [payload]; omega
                          have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                          by_cases hfit : 1 + 4 + payload ≤ (first :: d0 :: d1 :: d2 :: d3 :: rest).length
                          · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64).ult
                                (BitVec.ofNat 64 payload) = false := by bv_arith
                            dsimp only [payload] at hcmpFit
                            try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                            wp_steps
                            simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            by_cases hflag : 248 ≤ first.toNat
                            · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                              wp_steps
                              array20slow_done using hmodel
                            · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                              wp_steps
                              array20slow_done using hmodel
                          · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64).ult
                                (BitVec.ofNat 64 payload) = true := by bv_arith
                            dsimp only [payload] at hcmpFit
                            try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                            wp_steps
                            simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            array20slow_done using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            simp only [hwid]
                            wp_steps
                            simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                            let payload := 256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat
                            have hbound : payload < 2^64 := by
                              have hbnd := bigEndian_fits [d0, d1, d2, d3, d4] (by simp)
                              simpa [bigEndian, payload] using hbnd
                            have hmodel := long_fields first (d0 :: d1 :: d2 :: d3 :: d4 :: rest) width payload
                              (by omega) hl rfl hfield hhead
                              (by rw [hwid]; simp [bigEndian, payload]) hbound
                            simp only [hwid] at hmodel
                            have hlarge : ¬payload ≤ 55 := by
                              have hnonzero : d0.toNat ≠ 0 := by
                                intro hz0
                                apply hz
                                apply UInt8.eq_iff_toBitVec_eq.mpr
                                apply BitVec.eq_of_toNat_eq
                                exact hz0
                              dsimp [payload]; omega
                            have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                            by_cases hfit : 1 + 5 + payload ≤ (first :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length
                            · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64).ult
                                  (BitVec.ofNat 64 payload) = false := by bv_arith
                              dsimp only [payload] at hcmpFit
                              try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                              wp_steps
                              simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              by_cases hflag : 248 ≤ first.toNat
                              · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                                wp_steps
                                array20slow_done using hmodel
                              · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                                wp_steps
                                array20slow_done using hmodel
                            · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64).ult
                                  (BitVec.ofNat 64 payload) = true := by bv_arith
                              dsimp only [payload] at hcmpFit
                              try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                              wp_steps
                              simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              array20slow_done using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              simp only [hwid]
                              wp_steps
                              simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                              let payload := 256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat
                              have hbound : payload < 2^64 := by
                                have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5] (by simp)
                                simpa [bigEndian, payload] using hbnd
                              have hmodel := long_fields first (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) width payload
                                (by omega) hl rfl hfield hhead
                                (by rw [hwid]; simp [bigEndian, payload]) hbound
                              simp only [hwid] at hmodel
                              have hlarge : ¬payload ≤ 55 := by
                                have hnonzero : d0.toNat ≠ 0 := by
                                  intro hz0
                                  apply hz
                                  apply UInt8.eq_iff_toBitVec_eq.mpr
                                  apply BitVec.eq_of_toNat_eq
                                  exact hz0
                                dsimp [payload]; omega
                              have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                              by_cases hfit : 1 + 6 + payload ≤ (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length
                              · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64).ult
                                    (BitVec.ofNat 64 payload) = false := by bv_arith
                                dsimp only [payload] at hcmpFit
                                try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                wp_steps
                                simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                by_cases hflag : 248 ≤ first.toNat
                                · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                                  wp_steps
                                  array20slow_done using hmodel
                                · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                                  wp_steps
                                  array20slow_done using hmodel
                              · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64).ult
                                    (BitVec.ofNat 64 payload) = true := by bv_arith
                                dsimp only [payload] at hcmpFit
                                try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                wp_steps
                                simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                array20slow_done using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                              | cons d6 rest =>
                                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                simp only [hwid]
                                wp_steps
                                simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                                let payload := 256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat
                                have hbound : payload < 2^64 := by
                                  have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5, d6] (by simp)
                                  simpa [bigEndian, payload] using hbnd
                                have hmodel := long_fields first (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest) width payload
                                  (by omega) hl rfl hfield hhead
                                  (by rw [hwid]; simp [bigEndian, payload]) hbound
                                simp only [hwid] at hmodel
                                have hlarge : ¬payload ≤ 55 := by
                                  have hnonzero : d0.toNat ≠ 0 := by
                                    intro hz0
                                    apply hz
                                    apply UInt8.eq_iff_toBitVec_eq.mpr
                                    apply BitVec.eq_of_toNat_eq
                                    exact hz0
                                  dsimp [payload]; omega
                                have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                                by_cases hfit : 1 + 7 + payload ≤ (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length
                                · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64).ult
                                      (BitVec.ofNat 64 payload) = false := by bv_arith
                                  dsimp only [payload] at hcmpFit
                                  try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                  wp_steps
                                  simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  by_cases hflag : 248 ≤ first.toNat
                                  · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                                    wp_steps
                                    array20slow_done using hmodel
                                  · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                                    wp_steps
                                    array20slow_done using hmodel
                                · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64).ult
                                      (BitVec.ofNat 64 payload) = true := by bv_arith
                                  dsimp only [payload] at hcmpFit
                                  try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                  wp_steps
                                  simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  array20slow_done using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                              | cons d6 rest =>
                                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                                | cons d7 rest =>
                                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                  simp only [hwid]
                                  wp_steps
                                  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
                                  let payload := 256 * (256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat) + d7.toNat
                                  have hbound : payload < 2^64 := by
                                    have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5, d6, d7] (by simp)
                                    simpa [bigEndian, payload] using hbnd
                                  have hmodel := long_fields first (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest) width payload
                                    (by omega) hl rfl hfield hhead
                                    (by rw [hwid]; simp [bigEndian, payload]) hbound
                                  simp only [hwid] at hmodel
                                  have hlarge : ¬payload ≤ 55 := by
                                    have hnonzero : d0.toNat ≠ 0 := by
                                      intro hz0
                                      apply hz
                                      apply UInt8.eq_iff_toBitVec_eq.mpr
                                      apply BitVec.eq_of_toNat_eq
                                      exact hz0
                                    dsimp [payload]; omega
                                  have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                                  by_cases hfit : 1 + 8 + payload ≤ (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length
                                  · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64).ult
                                        (BitVec.ofNat 64 payload) = false := by bv_arith
                                    dsimp only [payload] at hcmpFit
                                    try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                    wp_steps
                                    simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    by_cases hflag : 248 ≤ first.toNat
                                    · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
                                      wp_steps
                                      array20slow_done using hmodel
                                    · have hcmpFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
                                      wp_steps
                                      array20slow_done using hmodel
                                  · have hcmpFit : (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64).ult
                                        (BitVec.ofNat 64 payload) = true := by bv_arith
                                    dsimp only [payload] at hcmpFit
                                    try simp only [hcmpFit, Bool.false_eq_true, ↓reduceIte]
                                    wp_steps
                                    simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    array20slow_done using hmodel


theorem array20fallback_ok [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 1) rlpPl1.base
      (arrayFallbackSpec 20 bytes) := by
  have h : let prog := rlpPC1.rebase rlpPl1.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_array_slow::<20>")
        (arrayFallbackSpec 20 bytes) := by
    cases bytes with
    | nil => exact array20slow_empty
    | cons first tail => exact array20slow_cons first tail
  dsimp only at h
  simp only [Program.fnAddr_rebase, rlpPC1_fnOff_0x0, BitVec.add_zero] at h
  exact h

end CaseStudies.AlloyRlp.Proofs
