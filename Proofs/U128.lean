module

public import CaseStudies.AlloyRlp.Proofs.U128Slow
public import CaseStudies.AlloyRlp.Proofs.U128Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

macro "u128_return " "using " model:ident " normalize " low:ident high:ident : tactic =>
  `(tactic| (
    simp only [$model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => try simp only [byte_zext, BitVec.or_zero, fold_byte_nat,
      scalar_consumed, u16_consumed_two, u16_consumed_three, u32_consumed_four, u32_consumed_five,
      u64_consumed_6, u64_consumed_7, u64_consumed_8, u64_consumed_9,
      u128_consumed_10, u128_consumed_11, u128_consumed_12, u128_consumed_13,
      u128_consumed_14, u128_consumed_15, u128_consumed_16, u128_consumed_17]
    wp_conv_pre => try simp only [$high:ident]
    wp_conv_pre => try simp only [$low:ident]
    wp_conv_pre => try simp only [u128_wide_low_9, u128_wide_low_10, u128_wide_low_11, u128_wide_low_12, u128_wide_low_13, u128_wide_low_14, u128_wide_low_15, u128_wide_low_16]
    wp_conv_pre => try simp only [u64_wide_1, u64_wide_2, u64_wide_3, u64_wide_4, u64_wide_5, u64_wide_6, u64_wide_7, u64_wide_8]
    wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
      pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    wp_done))
theorem u128_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 16 (first :: tail)) :
    let prog := rlpPC14.rebase rlpPl14.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u128")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU128 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hsmall : first.toNat ≤ 144 := by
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
    (show initial.length = (fourWords (scalarFields (decodeU128 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
    have hm := u128_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      u128_return using hm normalize scalar_consumed scalar_consumed
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      u128_return using hm normalize scalar_consumed scalar_consumed
  · have hb : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 ∨ first.toNat = 131 ∨ first.toNat = 132 ∨ first.toNat = 133 ∨ first.toNat = 134 ∨ first.toNat = 135 ∨ first.toNat = 136 ∨ first.toNat = 137 ∨ first.toNat = 138 ∨ first.toNat = 139 ∨ first.toNat = 140 ∨ first.toNat = 141 ∨ first.toNat = 142 ∨ first.toNat = 143 ∨ first.toNat = 144 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
    · have he : first = 128 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 128#8
        bv_arith
      subst first
      wp_steps
      have hm := u128_80_fields tail
      u128_return using hm normalize scalar_consumed scalar_consumed
    · have he : first = 129 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 129#8
        bv_arith
      subst first
      have htail : 1 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
        try simp only [show UInt8.toBitVec 129 = 129#8 from rfl]
        have hlenFit : 1 < (129 :: d0 :: rest : List UInt8).length := by simp
        have hfits : (BitVec.ofNat 64 (129 :: d0 :: rest : List UInt8).length).ule 1#64 = false := by bv_arith
        wp_steps
        have hsv : d0.toBitVec.toNat = d0.toNat := rfl
        by_cases hs : d0.toNat < 128
        · have hsb : d0.toBitVec.getLsbD 7 = false := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_false (by omega)
          try simp only [hsb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          wp_steps
          have hm := u128_81_fields d0 rest
          simp only [hs, ↓reduceIte] at hm
          u128_return using hm normalize scalar_consumed scalar_consumed
        · have hsb : d0.toBitVec.getLsbD 7 = true := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_true (by omega)
          try simp only [hsb, beq_self_eq_true, ↓reduceIte]
          by_cases hw : 16 < (129 :: d0 :: rest : List UInt8).length
          ·
            have hrest : 15 ≤ rest.length := by simp only [List.length_cons] at hw; omega
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
            | cons extra1 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
              | cons extra2 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                | cons extra3 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                  | cons extra4 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                    | cons extra5 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra6 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra7 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra8 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra9 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra10 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra11 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra12 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra13 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra14 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra15 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (129 :: d0 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: extra14 :: extra15 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_81_fields d0 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: extra14 :: extra15 :: rest)
                                          simp only [hs, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
          · have hwideCmp : (BitVec.ofNat 64 (129 :: d0 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
            wp_steps
            have hm := u128_81_fields d0 rest
            simp only [hs, ↓reduceIte] at hm
            u128_return using hm normalize scalar_consumed scalar_consumed
    · have he : first = 130 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 130#8
        bv_arith
      subst first
      have htail : 2 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
          try simp only [show UInt8.toBitVec 130 = 130#8 from rfl]
          have hlenFit : 2 < (130 :: d0 :: d1 :: rest : List UInt8).length := by simp
          have hfits : (BitVec.ofNat 64 (130 :: d0 :: d1 :: rest : List UInt8).length).ule 2#64 = false := by bv_arith
          wp_steps
          by_cases hz : d0 = 0
          · subst d0
            wp_steps
            have hm := u128_82_fields 0 d1 rest
            simp only [↓reduceIte] at hm
            u128_return using hm normalize scalar_consumed scalar_consumed
          · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
              intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
              change d0.toBitVec = 0#8
              bv_bits
            have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
            by_cases hw : 16 < (130 :: d0 :: d1 :: rest : List UInt8).length
            ·
              have hrest : 14 ≤ rest.length := by simp only [List.length_cons] at hw; omega
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
              | cons extra1 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                | cons extra2 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                  | cons extra3 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                    | cons extra4 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra5 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra6 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra7 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra8 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra9 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra10 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra11 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra12 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra13 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra14 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (130 :: d0 :: d1 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: extra14 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_82_fields d0 d1 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: extra14 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
            · have hwideCmp : (BitVec.ofNat 64 (130 :: d0 :: d1 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
              wp_steps
              have hm := u128_82_fields d0 d1 rest
              simp only [hz, ↓reduceIte] at hm
              u128_return using hm normalize u128_loop_low_2 u128_loop_high_2
    · have he : first = 131 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 131#8
        bv_arith
      subst first
      have htail : 3 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
            try simp only [show UInt8.toBitVec 131 = 131#8 from rfl]
            have hlenFit : 3 < (131 :: d0 :: d1 :: d2 :: rest : List UInt8).length := by simp
            have hfits : (BitVec.ofNat 64 (131 :: d0 :: d1 :: d2 :: rest : List UInt8).length).ule 3#64 = false := by bv_arith
            wp_steps
            by_cases hz : d0 = 0
            · subst d0
              wp_steps
              have hm := u128_83_fields 0 d1 d2 rest
              simp only [↓reduceIte] at hm
              u128_return using hm normalize scalar_consumed scalar_consumed
            · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                change d0.toBitVec = 0#8
                bv_bits
              have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
              by_cases hw : 16 < (131 :: d0 :: d1 :: d2 :: rest : List UInt8).length
              ·
                have hrest : 13 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                | cons extra1 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                  | cons extra2 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                    | cons extra3 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra4 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra5 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra6 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra7 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra8 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra9 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra10 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra11 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra12 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra13 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (131 :: d0 :: d1 :: d2 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_83_fields d0 d1 d2 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: extra13 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
              · have hwideCmp : (BitVec.ofNat 64 (131 :: d0 :: d1 :: d2 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                wp_steps
                have hm := u128_83_fields d0 d1 d2 rest
                simp only [hz, ↓reduceIte] at hm
                u128_return using hm normalize u128_loop_low_3 u128_loop_high_3
    · have he : first = 132 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 132#8
        bv_arith
      subst first
      have htail : 4 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
              try simp only [show UInt8.toBitVec 132 = 132#8 from rfl]
              have hlenFit : 4 < (132 :: d0 :: d1 :: d2 :: d3 :: rest : List UInt8).length := by simp
              have hfits : (BitVec.ofNat 64 (132 :: d0 :: d1 :: d2 :: d3 :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
              wp_steps
              by_cases hz : d0 = 0
              · subst d0
                wp_steps
                have hm := u128_84_fields 0 d1 d2 d3 rest
                simp only [↓reduceIte] at hm
                u128_return using hm normalize scalar_consumed scalar_consumed
              · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                  intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                  change d0.toBitVec = 0#8
                  bv_bits
                have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                by_cases hw : 16 < (132 :: d0 :: d1 :: d2 :: d3 :: rest : List UInt8).length
                ·
                  have hrest : 12 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                  | cons extra1 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                    | cons extra2 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra3 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra4 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra5 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra6 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra7 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra8 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra9 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra10 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra11 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra12 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (132 :: d0 :: d1 :: d2 :: d3 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_84_fields d0 d1 d2 d3 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: extra12 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                · have hwideCmp : (BitVec.ofNat 64 (132 :: d0 :: d1 :: d2 :: d3 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                  wp_steps
                  have hm := u128_84_fields d0 d1 d2 d3 rest
                  simp only [hz, ↓reduceIte] at hm
                  u128_return using hm normalize u128_loop_low_4 u128_loop_high_4
    · have he : first = 133 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 133#8
        bv_arith
      subst first
      have htail : 5 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                try simp only [show UInt8.toBitVec 133 = 133#8 from rfl]
                have hlenFit : 5 < (133 :: d0 :: d1 :: d2 :: d3 :: d4 :: rest : List UInt8).length := by simp
                have hfits : (BitVec.ofNat 64 (133 :: d0 :: d1 :: d2 :: d3 :: d4 :: rest : List UInt8).length).ule 5#64 = false := by bv_arith
                wp_steps
                by_cases hz : d0 = 0
                · subst d0
                  wp_steps
                  have hm := u128_85_fields 0 d1 d2 d3 d4 rest
                  simp only [↓reduceIte] at hm
                  u128_return using hm normalize scalar_consumed scalar_consumed
                · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                    intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                    change d0.toBitVec = 0#8
                    bv_bits
                  have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                  by_cases hw : 16 < (133 :: d0 :: d1 :: d2 :: d3 :: d4 :: rest : List UInt8).length
                  ·
                    have hrest : 11 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                    | cons extra1 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra2 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra3 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra4 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra5 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra6 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra7 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra8 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra9 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra10 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra11 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (133 :: d0 :: d1 :: d2 :: d3 :: d4 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_85_fields d0 d1 d2 d3 d4 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: extra11 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                  · have hwideCmp : (BitVec.ofNat 64 (133 :: d0 :: d1 :: d2 :: d3 :: d4 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                    wp_steps
                    have hm := u128_85_fields d0 d1 d2 d3 d4 rest
                    simp only [hz, ↓reduceIte] at hm
                    u128_return using hm normalize u128_loop_low_5 u128_loop_high_5
    · have he : first = 134 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 134#8
        bv_arith
      subst first
      have htail : 6 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                  try simp only [show UInt8.toBitVec 134 = 134#8 from rfl]
                  have hlenFit : 6 < (134 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest : List UInt8).length := by simp
                  have hfits : (BitVec.ofNat 64 (134 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest : List UInt8).length).ule 6#64 = false := by bv_arith
                  wp_steps
                  by_cases hz : d0 = 0
                  · subst d0
                    wp_steps
                    have hm := u128_86_fields 0 d1 d2 d3 d4 d5 rest
                    simp only [↓reduceIte] at hm
                    u128_return using hm normalize scalar_consumed scalar_consumed
                  · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                      intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                      change d0.toBitVec = 0#8
                      bv_bits
                    have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                    by_cases hw : 16 < (134 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest : List UInt8).length
                    ·
                      have hrest : 10 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                      | cons extra1 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra2 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra3 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra4 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra5 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra6 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra7 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra8 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra9 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra10 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (134 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_86_fields d0 d1 d2 d3 d4 d5 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: extra10 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                    · have hwideCmp : (BitVec.ofNat 64 (134 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                      wp_steps
                      have hm := u128_86_fields d0 d1 d2 d3 d4 d5 rest
                      simp only [hz, ↓reduceIte] at hm
                      u128_return using hm normalize u128_loop_low_6 u128_loop_high_6
    · have he : first = 135 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 135#8
        bv_arith
      subst first
      have htail : 7 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                    try simp only [show UInt8.toBitVec 135 = 135#8 from rfl]
                    have hlenFit : 7 < (135 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest : List UInt8).length := by simp
                    have hfits : (BitVec.ofNat 64 (135 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest : List UInt8).length).ule 7#64 = false := by bv_arith
                    wp_steps
                    by_cases hz : d0 = 0
                    · subst d0
                      wp_steps
                      have hm := u128_87_fields 0 d1 d2 d3 d4 d5 d6 rest
                      simp only [↓reduceIte] at hm
                      u128_return using hm normalize scalar_consumed scalar_consumed
                    · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                        change d0.toBitVec = 0#8
                        bv_bits
                      have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                      by_cases hw : 16 < (135 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest : List UInt8).length
                      ·
                        have hrest : 9 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                        | cons extra1 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra2 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra3 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra4 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra5 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra6 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra7 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra8 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra9 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (135 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_87_fields d0 d1 d2 d3 d4 d5 d6 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: extra9 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                      · have hwideCmp : (BitVec.ofNat 64 (135 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                        wp_steps
                        have hm := u128_87_fields d0 d1 d2 d3 d4 d5 d6 rest
                        simp only [hz, ↓reduceIte] at hm
                        u128_return using hm normalize u128_loop_low_7 u128_loop_high_7
    · have he : first = 136 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 136#8
        bv_arith
      subst first
      have htail : 8 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                      try simp only [show UInt8.toBitVec 136 = 136#8 from rfl]
                      have hlenFit : 8 < (136 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest : List UInt8).length := by simp
                      have hfits : (BitVec.ofNat 64 (136 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                      wp_steps
                      by_cases hz : d0 = 0
                      · subst d0
                        wp_steps
                        have hm := u128_88_fields 0 d1 d2 d3 d4 d5 d6 d7 rest
                        simp only [↓reduceIte] at hm
                        u128_return using hm normalize scalar_consumed scalar_consumed
                      · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                          intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                          change d0.toBitVec = 0#8
                          bv_bits
                        have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                        by_cases hw : 16 < (136 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest : List UInt8).length
                        ·
                          have hrest : 8 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                          | cons extra1 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra2 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra3 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra4 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra5 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra6 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra7 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra8 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (136 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_88_fields d0 d1 d2 d3 d4 d5 d6 d7 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: extra8 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                        · have hwideCmp : (BitVec.ofNat 64 (136 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                          wp_steps
                          have hm := u128_88_fields d0 d1 d2 d3 d4 d5 d6 d7 rest
                          simp only [hz, ↓reduceIte] at hm
                          u128_return using hm normalize u128_loop_low_8 u128_loop_high_8
    · have he : first = 137 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 137#8
        bv_arith
      subst first
      have htail : 9 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                        try simp only [show UInt8.toBitVec 137 = 137#8 from rfl]
                        have hlenFit : 9 < (137 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: rest : List UInt8).length := by simp
                        have hfits : (BitVec.ofNat 64 (137 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: rest : List UInt8).length).ule 9#64 = false := by bv_arith
                        wp_steps
                        by_cases hz : d0 = 0
                        · subst d0
                          wp_steps
                          have hm := u128_89_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 rest
                          simp only [↓reduceIte] at hm
                          u128_return using hm normalize scalar_consumed scalar_consumed
                        · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                            intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                            change d0.toBitVec = 0#8
                            bv_bits
                          have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                          by_cases hw : 16 < (137 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: rest : List UInt8).length
                          ·
                            have hrest : 7 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                            | cons extra1 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra2 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra3 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra4 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra5 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra6 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra7 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (137 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_89_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                          · have hwideCmp : (BitVec.ofNat 64 (137 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                            wp_steps
                            have hm := u128_89_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 rest
                            simp only [hz, ↓reduceIte] at hm
                            u128_return using hm normalize u128_loop_low_9 u128_loop_high_9
    · have he : first = 138 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 138#8
        bv_arith
      subst first
      have htail : 10 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          try simp only [show UInt8.toBitVec 138 = 138#8 from rfl]
                          have hlenFit : 10 < (138 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: rest : List UInt8).length := by simp
                          have hfits : (BitVec.ofNat 64 (138 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: rest : List UInt8).length).ule 10#64 = false := by bv_arith
                          wp_steps
                          by_cases hz : d0 = 0
                          · subst d0
                            wp_steps
                            have hm := u128_8a_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 rest
                            simp only [↓reduceIte] at hm
                            u128_return using hm normalize scalar_consumed scalar_consumed
                          · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                              intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                              change d0.toBitVec = 0#8
                              bv_bits
                            have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                            by_cases hw : 16 < (138 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: rest : List UInt8).length
                            ·
                              have hrest : 6 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                              | cons extra1 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra2 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra3 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra4 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra5 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra6 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (138 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8a_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                            · have hwideCmp : (BitVec.ofNat 64 (138 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                              wp_steps
                              have hm := u128_8a_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 rest
                              simp only [hz, ↓reduceIte] at hm
                              u128_return using hm normalize u128_loop_low_10 u128_loop_high_10
    · have he : first = 139 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 139#8
        bv_arith
      subst first
      have htail : 11 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                            try simp only [show UInt8.toBitVec 139 = 139#8 from rfl]
                            have hlenFit : 11 < (139 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: rest : List UInt8).length := by simp
                            have hfits : (BitVec.ofNat 64 (139 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: rest : List UInt8).length).ule 11#64 = false := by bv_arith
                            wp_steps
                            by_cases hz : d0 = 0
                            · subst d0
                              wp_steps
                              have hm := u128_8b_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 rest
                              simp only [↓reduceIte] at hm
                              u128_return using hm normalize scalar_consumed scalar_consumed
                            · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                change d0.toBitVec = 0#8
                                bv_bits
                              have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                              by_cases hw : 16 < (139 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: rest : List UInt8).length
                              ·
                                have hrest : 5 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                | cons extra1 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra2 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra3 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra4 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra5 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (139 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8b_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                              · have hwideCmp : (BitVec.ofNat 64 (139 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                                wp_steps
                                have hm := u128_8b_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 rest
                                simp only [hz, ↓reduceIte] at hm
                                u128_return using hm normalize u128_loop_low_11 u128_loop_high_11
    · have he : first = 140 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 140#8
        bv_arith
      subst first
      have htail : 12 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons d11 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                              try simp only [show UInt8.toBitVec 140 = 140#8 from rfl]
                              have hlenFit : 12 < (140 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: rest : List UInt8).length := by simp
                              have hfits : (BitVec.ofNat 64 (140 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: rest : List UInt8).length).ule 12#64 = false := by bv_arith
                              wp_steps
                              by_cases hz : d0 = 0
                              · subst d0
                                wp_steps
                                have hm := u128_8c_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 rest
                                simp only [↓reduceIte] at hm
                                u128_return using hm normalize scalar_consumed scalar_consumed
                              · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                  intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                  change d0.toBitVec = 0#8
                                  bv_bits
                                have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                                by_cases hw : 16 < (140 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: rest : List UInt8).length
                                ·
                                  have hrest : 4 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                  | cons extra1 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra2 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra3 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra4 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (140 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: extra1 :: extra2 :: extra3 :: extra4 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8c_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 (extra1 :: extra2 :: extra3 :: extra4 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                                · have hwideCmp : (BitVec.ofNat 64 (140 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                                  wp_steps
                                  have hm := u128_8c_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 rest
                                  simp only [hz, ↓reduceIte] at hm
                                  u128_return using hm normalize u128_loop_low_12 u128_loop_high_12
    · have he : first = 141 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 141#8
        bv_arith
      subst first
      have htail : 13 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons d11 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                              | cons d12 rest =>
                                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                try simp only [show UInt8.toBitVec 141 = 141#8 from rfl]
                                have hlenFit : 13 < (141 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: rest : List UInt8).length := by simp
                                have hfits : (BitVec.ofNat 64 (141 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: rest : List UInt8).length).ule 13#64 = false := by bv_arith
                                wp_steps
                                by_cases hz : d0 = 0
                                · subst d0
                                  wp_steps
                                  have hm := u128_8d_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 rest
                                  simp only [↓reduceIte] at hm
                                  u128_return using hm normalize scalar_consumed scalar_consumed
                                · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                    intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                    change d0.toBitVec = 0#8
                                    bv_bits
                                  have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                                  by_cases hw : 16 < (141 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: rest : List UInt8).length
                                  ·
                                    have hrest : 3 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                    | cons extra1 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra2 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra3 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (141 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: extra1 :: extra2 :: extra3 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8d_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 (extra1 :: extra2 :: extra3 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                                  · have hwideCmp : (BitVec.ofNat 64 (141 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                                    wp_steps
                                    have hm := u128_8d_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 rest
                                    simp only [hz, ↓reduceIte] at hm
                                    u128_return using hm normalize u128_loop_low_13 u128_loop_high_13
    · have he : first = 142 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 142#8
        bv_arith
      subst first
      have htail : 14 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons d11 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                              | cons d12 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                | cons d13 rest =>
                                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                  try simp only [show UInt8.toBitVec 142 = 142#8 from rfl]
                                  have hlenFit : 14 < (142 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: rest : List UInt8).length := by simp
                                  have hfits : (BitVec.ofNat 64 (142 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: rest : List UInt8).length).ule 14#64 = false := by bv_arith
                                  wp_steps
                                  by_cases hz : d0 = 0
                                  · subst d0
                                    wp_steps
                                    have hm := u128_8e_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 rest
                                    simp only [↓reduceIte] at hm
                                    u128_return using hm normalize scalar_consumed scalar_consumed
                                  · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                      intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                      change d0.toBitVec = 0#8
                                      bv_bits
                                    have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                                    by_cases hw : 16 < (142 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: rest : List UInt8).length
                                    ·
                                      have hrest : 2 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                      | cons extra1 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra2 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (142 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: extra1 :: extra2 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8e_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 (extra1 :: extra2 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                                    · have hwideCmp : (BitVec.ofNat 64 (142 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                                      wp_steps
                                      have hm := u128_8e_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 rest
                                      simp only [hz, ↓reduceIte] at hm
                                      u128_return using hm normalize u128_loop_low_14 u128_loop_high_14
    · have he : first = 143 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 143#8
        bv_arith
      subst first
      have htail : 15 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons d11 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                              | cons d12 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                | cons d13 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                  | cons d14 rest =>
                                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                    try simp only [show UInt8.toBitVec 143 = 143#8 from rfl]
                                    have hlenFit : 15 < (143 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: rest : List UInt8).length := by simp
                                    have hfits : (BitVec.ofNat 64 (143 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: rest : List UInt8).length).ule 15#64 = false := by bv_arith
                                    wp_steps
                                    by_cases hz : d0 = 0
                                    · subst d0
                                      wp_steps
                                      have hm := u128_8f_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 rest
                                      simp only [↓reduceIte] at hm
                                      u128_return using hm normalize scalar_consumed scalar_consumed
                                    · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                        change d0.toBitVec = 0#8
                                        bv_bits
                                      have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                                      by_cases hw : 16 < (143 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: rest : List UInt8).length
                                      ·
                                        have hrest : 1 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at hrest; omega
                                        | cons extra1 rest =>
                                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                          have hwideCmp : (BitVec.ofNat 64 (143 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: extra1 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                          wp_steps
                                          wp_conv_pre => rw [scalar_ro16_frame]
                                          wp_step
                                          wp_steps
                                          have hm := u128_8f_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 (extra1 :: rest)
                                          simp only [hz, ↓reduceIte] at hm
                                          u128_return using hm normalize scalar_consumed scalar_consumed
                                      · have hwideCmp : (BitVec.ofNat 64 (143 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: rest : List UInt8).length).ule 16#64 = true := by bv_arith
                                        wp_steps
                                        have hm := u128_8f_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 rest
                                        simp only [hz, ↓reduceIte] at hm
                                        u128_return using hm normalize u128_loop_low_15 u128_loop_high_15
    · have he : first = 144 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 144#8
        bv_arith
      subst first
      have htail : 16 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons d0 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons d1 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons d2 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons d3 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons d4 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons d5 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons d6 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons d7 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons d8 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons d9 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons d10 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons d11 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                              | cons d12 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                | cons d13 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                  | cons d14 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                    | cons d15 rest =>
                                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                                      try simp only [show UInt8.toBitVec 144 = 144#8 from rfl]
                                      have hlenFit : 16 < (144 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest : List UInt8).length := by simp
                                      have hfits : (BitVec.ofNat 64 (144 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                      wp_steps
                                      by_cases hz : d0 = 0
                                      · subst d0
                                        wp_steps
                                        have hm := u128_90_fields 0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 rest
                                        simp only [↓reduceIte] at hm
                                        u128_return using hm normalize scalar_consumed scalar_consumed
                                      · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec) ≠ 0#32 := by
                                          intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                                          change d0.toBitVec = 0#8
                                          bv_bits
                                        have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 d0.toBitVec)) ≠ 0#64 := by bv_bits
                                        have hwideCmp : (BitVec.ofNat 64 (144 :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: d8 :: d9 :: d10 :: d11 :: d12 :: d13 :: d14 :: d15 :: rest : List UInt8).length).ule 16#64 = false := by bv_arith
                                        wp_steps
                                        wp_conv_pre => rw [scalar_ro16_frame]
                                        wp_step
                                        wp_steps
                                        have hm := u128_90_fields d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 rest
                                        simp only [hz, ↓reduceIte] at hm
                                        u128_return using hm normalize scalar_consumed scalar_consumed

end CaseStudies.AlloyRlp.Proofs
