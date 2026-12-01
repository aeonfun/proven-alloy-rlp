module

public import CaseStudies.AlloyRlp.Proofs.Empty
public import CaseStudies.AlloyRlp.Proofs.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 2000000

theorem cons_ok (pl : Placement) (first : UInt8) (tail : List UInt8) :
    let prog := (headerProg pl).rebase pl.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode") (headerDecodeSpec (first :: tail)) := by
  dsimp only
  wp_entry
  clear hpre
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  refine SepWP.weaken_pre (sepConj_mono_right (region32_words _)) ?_
  rw [sepExists_sepConj_right]; apply SepWP.exists_elim; intro a
  rw [sepExists_sepConj_right]; apply SepWP.exists_elim; intro b
  rw [sepExists_sepConj_right]; apply SepWP.exists_elim; intro c
  rw [sepExists_sepConj_right]; apply SepWP.exists_elim; intro d
  unfold outputWords
  wp_conv_pre => simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  have hbit : first.toBitVec.getLsbD 7 = decide (128 ≤ first.toNat) := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    rfl
  by_cases hp : first.toNat < 128
  · have hb : first.toBitVec.getLsbD 7 = false :=
      hbit.trans (by simp only [show ¬128 ≤ first.toNat by omega, decide_false])
    simp only [hb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    wp_steps
    simp only [expectedOutput, outputFields, decodeHeader, hp, ↓reduceIte,
      outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
    wp_done
  · have hb : first.toBitVec.getLsbD 7 = true :=
      hbit.trans (by simp only [show 128 ≤ first.toNat by omega, decide_true])
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hu : first.toNat < 256 := first.toBitVec.isLt
    by_cases hs : first.toNat ≤ 183
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
      simp only [hbr, Bool.false_eq_true, ↓reduceIte]
      wp_steps
      have hsize : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
          BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
      simp only [hsize]
      by_cases hone : first.toNat - 128 = 1
      · wp_steps
        cases tail with
        | nil =>
          simp only [List.length_cons, List.length_nil] at *
          wp_steps
          have hmodel : outputFields [first] = (0, 0, 0, 1) := by
            simp [outputFields, decodeHeader, hp, hs, hone, explicitHeader, RlpError.code]
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons,
            List.map_nil, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
          wp_done
        | cons second rest =>
          have htail : BitVec.ofNat 64 (first :: second :: rest).length - 1#64 ≠ 0#64 := by
            have htwo : 2 ≤ (first :: second :: rest).length := by simp
            bv_arith
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
          wp_steps
          have hbit2 : second.toBitVec.getLsbD 7 = decide (128 ≤ second.toNat) := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            rfl
          by_cases hsecond : second.toNat < 128
          · have hb2 : second.toBitVec.getLsbD 7 = false :=
              hbit2.trans (by simp only [show ¬128 ≤ second.toNat by omega, decide_false])
            simp only [hb2, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            wp_steps
            have hmodel : outputFields (first :: second :: rest) = (0, 0, 0, 2) := by
              simp [outputFields, decodeHeader, hp, hs, hone, hsecond, RlpError.code]
            simp only [expectedOutput, hmodel, outputWords, inputBytes,
              List.map_cons, pointsToBytesRO_cons]
            wp_done
          · have hb2 : second.toBitVec.getLsbD 7 = true :=
              hbit2.trans (by simp only [show 128 ≤ second.toNat by omega, decide_true])
            simp only [hb2, beq_self_eq_true, ↓reduceIte]
            wp_steps
            have hmodel : outputFields (first :: second :: rest) = (0, 1, 1, 0) := by
              simp [outputFields, decodeHeader, hp, hs, hone, hsecond, explicitHeader]
            simp only [expectedOutput, hmodel, outputWords, inputBytes,
              List.map_cons, pointsToBytesRO_cons]
            wp_done
      · have hne : (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) != 1#32) = true := by
          bv_arith
        simp only [hne, ↓reduceIte]
        by_cases hfit : 1 + (first.toNat - 128) ≤ (first :: tail).length
        · have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (0, first.toNat - 128, 1, 0) := by
            simp only [outputFields, decodeHeader, hp, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, Bool.false_eq_true]
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
          wp_done
        · have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (0, 0, 0, 1) := by
            simp only [outputFields, decodeHeader, hp, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, RlpError.code]
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
          wp_done
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
      simp only [hbr, ↓reduceIte]
      wp_steps
      by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
      · have hlist :
            (200#32).ule (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by
          bv_bits
        simp only [hlist, ↓reduceIte]
        wp_steps
        have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&& 255#64 =
            BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
        simp only [hsize]
        by_cases hfit : 1 + (first.toNat - 192) ≤ (first :: tail).length
        · have hcmp : (BitVec.ofNat 64 (first.toNat - 192)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (1, first.toNat - 192, 1, 0) := by
            simp only [outputFields, decodeHeader, hp, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit]
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
          wp_done
        · have hcmp : (BitVec.ofNat 64 (first.toNat - 192)).ule
              (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by bv_arith
          wp_steps
          have hmodel : outputFields (first :: tail) = (0, 0, 0, 1) := by
            simp only [outputFields, decodeHeader, hp, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit, RlpError.code]
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
          wp_done
      · have hlist :
            (200#32).ule (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by
          bv_bits
        simp only [hlist, Bool.false_eq_true, ↓reduceIte]
        wp_steps
        let width := first.toNat - (if 248 ≤ first.toNat then 247 else 183)
        have hw : 1 ≤ width ∧ width ≤ 8 := by
          dsimp [width]
          split <;> omega
        have hsize :
            BitVec.zeroExtend 64
                (BitVec.zeroExtend 32 first.toBitVec -
                  if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then 4294967287#32
                  else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 width := by
          dsimp [width]
          by_cases hflag : 248 ≤ first.toNat
          · have ht : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
            simp only [ht, hflag, ↓reduceIte]
            bv_bits
          · have ht : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
            simp only [ht, hflag, Bool.false_eq_true, ↓reduceIte]
            bv_bits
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
          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
          wp_done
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
                rw [List.take_cons (by omega)]
                rfl
              dsimp only [width] at ht hhead
              have hmodel : outputFields (first :: 0 :: rest) = (0, 0, 0, 3) := by
                simp only [outputFields, decodeHeader, hp, hs, hl, ↓reduceIte, ht, hhead, RlpError.code]
              simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
              wp_done
            · have hnz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
                intro hzero
                apply hz
                apply UInt8.eq_iff_toBitVec_eq.mpr
                change d0.toBitVec = 0#8
                bv_arith
              wp_steps
              have hhead : ((d0 :: rest).take width).head? ≠ some 0 := by
                rw [List.take_cons (by omega)]
                exact fun he => hz (Option.some.inj he)
              have hflagOut :
                  (if (BitVec.ofNat 64 first.toNat).ule 247#64 = true then 0#64 else 1#64) =
                    BitVec.ofNat 64 (if 248 ≤ first.toNat then 1 else 0) := by
                by_cases hflag : 248 ≤ first.toNat
                · have hf : (BitVec.ofNat 64 first.toNat).ule 247#64 = false := by bv_arith
                  simp only [hf, hflag, Bool.false_eq_true, ↓reduceIte]
                · have hf : (BitVec.ofNat 64 first.toNat).ule 247#64 = true := by bv_arith
                  simp only [hf, hflag, ↓reduceIte]
              by_cases hw1 : width = 1
              · simp only [hw1]
                wp_steps
                simp only [byte_zext, hflagOut]
                have hbound : d0.toNat < 2 ^ 64 := by
                  have hu0 : d0.toNat < 256 := d0.toBitVec.isLt
                  omega
                have hmodel := long_fields first (d0 :: rest) width d0.toNat
                  (by omega) hl rfl hfield hhead
                  (by rw [hw1]; simp [bigEndian]) hbound
                simp only [hw1] at hmodel
                by_cases hsmall : d0.toNat ≤ 55
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = false := by bv_arith
                  wp_steps
                  simp only [hsmall, ↓reduceIte] at hmodel
                  simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                  wp_done
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = true := by bv_arith
                  by_cases hfit : 1 + 1 + d0.toNat ≤ (first :: d0 :: rest).length
                  · have hcmpFit : (BitVec.ofNat 64 d0.toNat).ule
                        (BitVec.ofNat 64 (first :: d0 :: rest).length - 2#64) = true := by bv_arith
                    wp_steps
                    simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                    wp_done
                  · have hcmpFit : (BitVec.ofNat 64 d0.toNat).ule
                        (BitVec.ofNat 64 (first :: d0 :: rest).length - 2#64) = false := by bv_arith
                    wp_steps
                    simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                    wp_done
              · by_cases hw2 : width = 2
                · cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                  | cons d1 rest =>
                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                    simp only [hw2]
                    wp_steps
                    simp only [pair_length]
                    simp only [byte_zext, hflagOut]
                    let payload := 256 * d0.toNat + d1.toNat
                    have hbound : payload < 2 ^ 64 := by
                      have hu0 : d0.toNat < 256 := d0.toBitVec.isLt
                      have hu1 : d1.toNat < 256 := d1.toBitVec.isLt
                      dsimp [payload]; omega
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
                    · have hcmpFit : (BitVec.ofNat 64 payload).ule
                          (BitVec.ofNat 64 (first :: d0 :: d1 :: rest).length - 3#64) = true := by bv_arith
                      wp_steps
                      simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                      wp_done
                    · have hcmpFit : (BitVec.ofNat 64 payload).ule
                          (BitVec.ofNat 64 (first :: d0 :: d1 :: rest).length - 3#64) = false := by bv_arith
                      wp_steps
                      simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                      wp_done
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
                        simp only [byte_zext, hflagOut]
                        simp only [BitVec.or_zero, fold_byte_nat]
                        let payload := 256 * (256 * d0.toNat + d1.toNat) + d2.toNat
                        have hbound : payload < 2 ^ 64 := by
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
                        · have hcmpFit : (BitVec.ofNat 64 payload).ule
                              (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: rest).length - 4#64) = true := by bv_arith
                          wp_steps
                          simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                          wp_done
                        · have hcmpFit : (BitVec.ofNat 64 payload).ule
                              (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: rest).length - 4#64) = false := by bv_arith
                          wp_steps
                          simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                          wp_done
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
                          simp only [byte_zext, hflagOut]
                          simp only [BitVec.or_zero, fold_byte_nat]
                          let payload := 256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat
                          have hbound : payload < 2 ^ 64 := by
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
                          · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64) = true := by bv_arith
                            wp_steps
                            simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                            wp_done
                          · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64) = false := by bv_arith
                            wp_steps
                            simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                            wp_done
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
                            simp only [byte_zext, hflagOut]
                            simp only [BitVec.or_zero, fold_byte_nat]
                            let payload := 256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat
                            have hbound : payload < 2 ^ 64 := by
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
                            · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                  (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64) = true := by bv_arith
                              wp_steps
                              simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                              wp_done
                            · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                  (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64) = false := by bv_arith
                              wp_steps
                              simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                              wp_done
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
                              simp only [byte_zext, hflagOut]
                              simp only [BitVec.or_zero, fold_byte_nat]
                              let payload := 256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat
                              have hbound : payload < 2 ^ 64 := by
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
                              · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                    (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64) = true := by bv_arith
                                wp_steps
                                simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                wp_done
                              · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                    (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64) = false := by bv_arith
                                wp_steps
                                simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                wp_done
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
                                simp only [byte_zext, hflagOut]
                                simp only [BitVec.or_zero, fold_byte_nat]
                                let payload := 256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat
                                have hbound : payload < 2 ^ 64 := by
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
                                · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                      (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64) = true := by bv_arith
                                  wp_steps
                                  simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                  wp_done
                                · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                      (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64) = false := by bv_arith
                                  wp_steps
                                  simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                  wp_done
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
                                  simp only [byte_zext, hflagOut]
                                  simp only [BitVec.or_zero, fold_byte_nat]
                                  let payload := 256 * (256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat) + d7.toNat
                                  have hbound : payload < 2 ^ 64 := by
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
                                  · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                        (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64) = true := by bv_arith
                                    wp_steps
                                    simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                    wp_done
                                  · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                        (BitVec.ofNat 64 (first :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64) = false := by bv_arith
                                    wp_steps
                                    simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    simp only [expectedOutput, hmodel, outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
                                    wp_done

end CaseStudies.AlloyRlp.Proofs
