module

public import CaseStudies.AlloyRlp.Proofs.ExactU64Model
public import CaseStudies.AlloyRlp.Proofs.U64Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

-- Normalize the concrete Boolean guard before resuming symbolic execution.
macro "exactU64_return " m:ident bytes:term " consumed " consumed:term " remaining " tail:term " using " model:ident : tactic =>
  `(tactic| (
    have hwhole : ($bytes : List UInt8).length < 2^64 := by assumption
    have hlength : ($bytes : List UInt8).length = $consumed + ($tail : List UInt8).length := by
      simp only [List.length_cons]; omega
    have hsubB := exactRemainingSubBool _ _ _ hlength hwhole
    have haddB := exactRemainingAddBool _ _ _ hlength hwhole (by decide)
    by_cases htrailing : ($tail : List UInt8) = []
    all_goals
      try simp only [htrailing, ↓reduceIte] at $model:ident
      simp only [List.length_eq_zero_iff, htrailing, decide_true, decide_false] at hsubB haddB
    all_goals try cases htrailing
    all_goals
      try simp only [↓reduceIte] at $model:ident
      try simp only [↓reduceIte, $model:ident]
      rw [← outputWords_fourWords]
      simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
      wp_conv_pre => try rw [u8_data]
      have htable := u8_table_length
      try simp only [hsubB, haddB, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      wp_steps
      repeat' (wp_step; wp_steps)
      try simp only [hsubB, haddB, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      wp_steps
      repeat' (wp_step; wp_steps)
      wp_conv_pre => try simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
      wp_conv_pre => try simp only [scalar_consumed, u16_consumed_two, u16_consumed_three,
        u32_consumed_four, u32_consumed_five, u64_consumed_6, u64_consumed_7, u64_consumed_8, u64_consumed_9,
        u64_wide_1, u64_wide_2, u64_wide_3, u64_wide_4, u64_wide_5, u64_wide_6, u64_wide_7, u64_wide_8]
      wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
        pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
      rw [memRegion_split_sub ($m).sp 4096 4008 88]
      rw [memRegion_split_sub ($m).sp 88 8 80]
      rw [memRegion_split_sub ($m).sp 80 8 72]
      rw [memRegion_split_sub ($m).sp 72 8 64]
      rw [memRegion_split_sub ($m).sp 64 8 56]
      rw [memRegion_split_sub ($m).sp 56 24 32]
      rw [memRegion_split_sub ($m).sp 32 8 24]
      rw [memRegion_split_sub ($m).sp 24 8 16]
      rw [memRegion_split_sub ($m).sp 16 8 8]
      wp_done))
theorem exactU64_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 8 (first :: tail)) :
    let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (u64ModeSpec rlpMpl true (first :: tail) initial)) := by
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
  have hargs : ∀ rv ∈ u64ModeArgs true (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [u64ModeArgs, decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [u64ModeArgs, decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [u64ModeArgs, decoderArgs])
  have hx3 := hargs (.gpr 3#5, 1#64) (by simp [u64ModeArgs, decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeExactU64 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
  wp_conv_pre => rw [memRegion_split (a.sp - 72#64) 8 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 72#64 + 8#64) 8 24 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  by_cases hp : first.toNat < 128
  · have hb : first.toBitVec.getLsbD 7 = false := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_false (by omega)
    simp only [hb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    wp_steps
    have hm := exactU64_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      exactU64_return a (0 :: tail) consumed 1 remaining tail using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      exactU64_return a (first :: tail) consumed 1 remaining tail using hm
  · have hb : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 ∨ first.toNat = 131 ∨ first.toNat = 132 ∨ first.toNat = 133 ∨ first.toNat = 134 ∨ first.toNat = 135 ∨ first.toNat = 136 := by omega
    rcases hcases with h80 | h81 | h82 | h83 | h84 | h85 | h86 | h87 | h88
    · have he : first = 128 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 128#8
        bv_arith
      subst first
      wp_steps
      have hm := exactU64_80_fields tail
      exactU64_return a (128 :: tail) consumed 1 remaining tail using hm
    · have he : first = 129 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 129#8
        bv_arith
      subst first
      have htail : 1 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
        try simp only [show UInt8.toBitVec 129 = 129#8 from rfl]
        have hlenFit : 1 < (129 :: b1 :: rest : List UInt8).length := by simp
        have hfits : (BitVec.ofNat 64 (129 :: b1 :: rest : List UInt8).length).ule 1#64 = false := by bv_arith
        wp_steps
        have hsv : b1.toBitVec.toNat = b1.toNat := rfl
        by_cases hs : b1.toNat < 128
        · have hsb : b1.toBitVec.getLsbD 7 = false := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_false (by omega)
          try simp only [hsb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          wp_steps
          have hm := exactU64_81_fields b1 rest
          simp only [hs, ↓reduceIte] at hm
          exactU64_return a (129 :: b1 :: rest) consumed 2 remaining rest using hm
        · have hsb : b1.toBitVec.getLsbD 7 = true := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_true (by omega)
          try simp only [hsb, beq_self_eq_true, ↓reduceIte]
          by_cases hw : 8 < (129 :: b1 :: rest : List UInt8).length
          ·
            have hrest : 7 ≤ rest.length := by simp only [List.length_cons] at hw; omega
            cases rest with
            | nil => simp at hrest
            | cons extra1 rest =>
              cases rest with
              | nil => simp at hrest
              | cons extra2 rest =>
                cases rest with
                | nil => simp at hrest
                | cons extra3 rest =>
                  cases rest with
                  | nil => simp at hrest
                  | cons extra4 rest =>
                    cases rest with
                    | nil => simp at hrest
                    | cons extra5 rest =>
                      cases rest with
                      | nil => simp at hrest
                      | cons extra6 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra7 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (129 :: b1 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_81_fields b1 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest)
                          simp only [hs, ↓reduceIte] at hm
                          exactU64_return a (129 :: b1 :: (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest)) consumed 2 remaining (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest) using hm
          · have hwideCmp : (BitVec.ofNat 64 (129 :: b1 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
            wp_steps 11
            have hm := exactU64_81_fields b1 rest
            simp only [hs, ↓reduceIte] at hm
            exactU64_return a (129 :: b1 :: rest) consumed 2 remaining rest using hm
    · have he : first = 130 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 130#8
        bv_arith
      subst first
      have htail : 2 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
          try simp only [show UInt8.toBitVec 130 = 130#8 from rfl]
          have hlenFit : 2 < (130 :: b1 :: b2 :: rest : List UInt8).length := by simp
          have hfits : (BitVec.ofNat 64 (130 :: b1 :: b2 :: rest : List UInt8).length).ule 2#64 = false := by bv_arith
          wp_steps
          by_cases hz : b1 = 0
          · subst b1
            wp_steps
            have hm := exactU64_82_fields 0 b2 rest
            simp only [↓reduceIte] at hm
            exactU64_return a (130 :: 0 :: b2 :: rest) consumed 3 remaining rest using hm
          · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
              intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
              change b1.toBitVec = 0#8
              bv_bits
            have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
            wp_steps
            by_cases hw : 8 < (130 :: b1 :: b2 :: rest : List UInt8).length
            ·
              have hrest : 6 ≤ rest.length := by simp only [List.length_cons] at hw; omega
              cases rest with
              | nil => simp at hrest
              | cons extra1 rest =>
                cases rest with
                | nil => simp at hrest
                | cons extra2 rest =>
                  cases rest with
                  | nil => simp at hrest
                  | cons extra3 rest =>
                    cases rest with
                    | nil => simp at hrest
                    | cons extra4 rest =>
                      cases rest with
                      | nil => simp at hrest
                      | cons extra5 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra6 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (130 :: b1 :: b2 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_82_fields b1 b2 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (130 :: b1 :: b2 :: (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest)) consumed 3 remaining (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest) using hm
            · have hwideCmp : (BitVec.ofNat 64 (130 :: b1 :: b2 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
              wp_steps 13
              have hm := exactU64_82_fields b1 b2 rest
              simp only [hz, ↓reduceIte] at hm
              exactU64_return a (130 :: b1 :: b2 :: rest) consumed 3 remaining rest using hm
    · have he : first = 131 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 131#8
        bv_arith
      subst first
      have htail : 3 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
            try simp only [show UInt8.toBitVec 131 = 131#8 from rfl]
            have hlenFit : 3 < (131 :: b1 :: b2 :: b3 :: rest : List UInt8).length := by simp
            have hfits : (BitVec.ofNat 64 (131 :: b1 :: b2 :: b3 :: rest : List UInt8).length).ule 3#64 = false := by bv_arith
            wp_steps
            by_cases hz : b1 = 0
            · subst b1
              wp_steps
              have hm := exactU64_83_fields 0 b2 b3 rest
              simp only [↓reduceIte] at hm
              exactU64_return a (131 :: 0 :: b2 :: b3 :: rest) consumed 4 remaining rest using hm
            · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                change b1.toBitVec = 0#8
                bv_bits
              have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
              wp_steps
              by_cases hw : 8 < (131 :: b1 :: b2 :: b3 :: rest : List UInt8).length
              ·
                have hrest : 5 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                cases rest with
                | nil => simp at hrest
                | cons extra1 rest =>
                  cases rest with
                  | nil => simp at hrest
                  | cons extra2 rest =>
                    cases rest with
                    | nil => simp at hrest
                    | cons extra3 rest =>
                      cases rest with
                      | nil => simp at hrest
                      | cons extra4 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra5 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (131 :: b1 :: b2 :: b3 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_83_fields b1 b2 b3 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (131 :: b1 :: b2 :: b3 :: (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest)) consumed 4 remaining (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest) using hm
              · have hwideCmp : (BitVec.ofNat 64 (131 :: b1 :: b2 :: b3 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                wp_steps 17
                have hm := exactU64_83_fields b1 b2 b3 rest
                simp only [hz, ↓reduceIte] at hm
                exactU64_return a (131 :: b1 :: b2 :: b3 :: rest) consumed 4 remaining rest using hm
    · have he : first = 132 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 132#8
        bv_arith
      subst first
      have htail : 4 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            cases rest with
            | nil => simp at htail
            | cons b4 rest =>
              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
              try simp only [show UInt8.toBitVec 132 = 132#8 from rfl]
              have hlenFit : 4 < (132 :: b1 :: b2 :: b3 :: b4 :: rest : List UInt8).length := by simp
              have hfits : (BitVec.ofNat 64 (132 :: b1 :: b2 :: b3 :: b4 :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
              wp_steps
              by_cases hz : b1 = 0
              · subst b1
                wp_steps
                have hm := exactU64_84_fields 0 b2 b3 b4 rest
                simp only [↓reduceIte] at hm
                exactU64_return a (132 :: 0 :: b2 :: b3 :: b4 :: rest) consumed 5 remaining rest using hm
              · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                  intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                  change b1.toBitVec = 0#8
                  bv_bits
                have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
                wp_steps
                by_cases hw : 8 < (132 :: b1 :: b2 :: b3 :: b4 :: rest : List UInt8).length
                ·
                  have hrest : 4 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                  cases rest with
                  | nil => simp at hrest
                  | cons extra1 rest =>
                    cases rest with
                    | nil => simp at hrest
                    | cons extra2 rest =>
                      cases rest with
                      | nil => simp at hrest
                      | cons extra3 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra4 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (132 :: b1 :: b2 :: b3 :: b4 :: extra1 :: extra2 :: extra3 :: extra4 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_84_fields b1 b2 b3 b4 (extra1 :: extra2 :: extra3 :: extra4 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (132 :: b1 :: b2 :: b3 :: b4 :: (extra1 :: extra2 :: extra3 :: extra4 :: rest)) consumed 5 remaining (extra1 :: extra2 :: extra3 :: extra4 :: rest) using hm
                · have hwideCmp : (BitVec.ofNat 64 (132 :: b1 :: b2 :: b3 :: b4 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                  wp_steps 21
                  have hm := exactU64_84_fields b1 b2 b3 b4 rest
                  simp only [hz, ↓reduceIte] at hm
                  exactU64_return a (132 :: b1 :: b2 :: b3 :: b4 :: rest) consumed 5 remaining rest using hm
    · have he : first = 133 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 133#8
        bv_arith
      subst first
      have htail : 5 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            cases rest with
            | nil => simp at htail
            | cons b4 rest =>
              cases rest with
              | nil => simp at htail
              | cons b5 rest =>
                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                try simp only [show UInt8.toBitVec 133 = 133#8 from rfl]
                have hlenFit : 5 < (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest : List UInt8).length := by simp
                have hfits : (BitVec.ofNat 64 (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest : List UInt8).length).ule 5#64 = false := by bv_arith
                wp_steps
                by_cases hz : b1 = 0
                · subst b1
                  wp_steps
                  have hm := exactU64_85_fields 0 b2 b3 b4 b5 rest
                  simp only [↓reduceIte] at hm
                  exactU64_return a (133 :: 0 :: b2 :: b3 :: b4 :: b5 :: rest) consumed 6 remaining rest using hm
                · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                    intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                    change b1.toBitVec = 0#8
                    bv_bits
                  have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
                  wp_steps
                  by_cases hw : 8 < (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest : List UInt8).length
                  ·
                    have hrest : 3 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                    cases rest with
                    | nil => simp at hrest
                    | cons extra1 rest =>
                      cases rest with
                      | nil => simp at hrest
                      | cons extra2 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: extra1 :: extra2 :: extra3 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_85_fields b1 b2 b3 b4 b5 (extra1 :: extra2 :: extra3 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: (extra1 :: extra2 :: extra3 :: rest)) consumed 6 remaining (extra1 :: extra2 :: extra3 :: rest) using hm
                  · have hwideCmp : (BitVec.ofNat 64 (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                    wp_steps 25
                    have hm := exactU64_85_fields b1 b2 b3 b4 b5 rest
                    simp only [hz, ↓reduceIte] at hm
                    exactU64_return a (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest) consumed 6 remaining rest using hm
    · have he : first = 134 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 134#8
        bv_arith
      subst first
      have htail : 6 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            cases rest with
            | nil => simp at htail
            | cons b4 rest =>
              cases rest with
              | nil => simp at htail
              | cons b5 rest =>
                cases rest with
                | nil => simp at htail
                | cons b6 rest =>
                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                  try simp only [show UInt8.toBitVec 134 = 134#8 from rfl]
                  have hlenFit : 6 < (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest : List UInt8).length := by simp
                  have hfits : (BitVec.ofNat 64 (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest : List UInt8).length).ule 6#64 = false := by bv_arith
                  wp_steps
                  by_cases hz : b1 = 0
                  · subst b1
                    wp_steps
                    have hm := exactU64_86_fields 0 b2 b3 b4 b5 b6 rest
                    simp only [↓reduceIte] at hm
                    exactU64_return a (134 :: 0 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest) consumed 7 remaining rest using hm
                  · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                      intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                      change b1.toBitVec = 0#8
                      bv_bits
                    have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
                    wp_steps
                    by_cases hw : 8 < (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest : List UInt8).length
                    ·
                      have hrest : 2 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                      cases rest with
                      | nil => simp at hrest
                      | cons extra1 rest =>
                        cases rest with
                        | nil => simp at hrest
                        | cons extra2 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: extra1 :: extra2 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_86_fields b1 b2 b3 b4 b5 b6 (extra1 :: extra2 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: (extra1 :: extra2 :: rest)) consumed 7 remaining (extra1 :: extra2 :: rest) using hm
                    · have hwideCmp : (BitVec.ofNat 64 (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                      wp_steps 29
                      have hm := exactU64_86_fields b1 b2 b3 b4 b5 b6 rest
                      simp only [hz, ↓reduceIte] at hm
                      exactU64_return a (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest) consumed 7 remaining rest using hm
    · have he : first = 135 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 135#8
        bv_arith
      subst first
      have htail : 7 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            cases rest with
            | nil => simp at htail
            | cons b4 rest =>
              cases rest with
              | nil => simp at htail
              | cons b5 rest =>
                cases rest with
                | nil => simp at htail
                | cons b6 rest =>
                  cases rest with
                  | nil => simp at htail
                  | cons b7 rest =>
                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                    try simp only [show UInt8.toBitVec 135 = 135#8 from rfl]
                    have hlenFit : 7 < (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length := by simp
                    have hfits : (BitVec.ofNat 64 (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length).ule 7#64 = false := by bv_arith
                    wp_steps
                    by_cases hz : b1 = 0
                    · subst b1
                      wp_steps
                      have hm := exactU64_87_fields 0 b2 b3 b4 b5 b6 b7 rest
                      simp only [↓reduceIte] at hm
                      exactU64_return a (135 :: 0 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) consumed 8 remaining rest using hm
                    · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                        change b1.toBitVec = 0#8
                        bv_bits
                      have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
                      wp_steps
                      by_cases hw : 8 < (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length
                      ·
                        have hrest : 1 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                        cases rest with
                        | nil => simp at hrest
                        | cons extra1 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          have hwideCmp : (BitVec.ofNat 64 (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: extra1 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                          wp_steps
                          wp_conv_pre => rw [scalar_ro8_frame]
                          wp_step
                          wp_steps 8
                          have hm := exactU64_87_fields b1 b2 b3 b4 b5 b6 b7 (extra1 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          exactU64_return a (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: (extra1 :: rest)) consumed 8 remaining (extra1 :: rest) using hm
                      · have hwideCmp : (BitVec.ofNat 64 (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                        wp_steps 33
                        have hm := exactU64_87_fields b1 b2 b3 b4 b5 b6 b7 rest
                        simp only [hz, ↓reduceIte] at hm
                        exactU64_return a (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) consumed 8 remaining rest using hm
    · have he : first = 136 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 136#8
        bv_arith
      subst first
      have htail : 8 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons b1 rest =>
        cases rest with
        | nil => simp at htail
        | cons b2 rest =>
          cases rest with
          | nil => simp at htail
          | cons b3 rest =>
            cases rest with
            | nil => simp at htail
            | cons b4 rest =>
              cases rest with
              | nil => simp at htail
              | cons b5 rest =>
                cases rest with
                | nil => simp at htail
                | cons b6 rest =>
                  cases rest with
                  | nil => simp at htail
                  | cons b7 rest =>
                    cases rest with
                    | nil => simp at htail
                    | cons b8 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                      try simp only [show UInt8.toBitVec 136 = 136#8 from rfl]
                      have hlenFit : 8 < (136 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest : List UInt8).length := by simp
                      have hfits : (BitVec.ofNat 64 (136 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                      wp_steps
                      by_cases hz : b1 = 0
                      · subst b1
                        wp_steps
                        have hm := exactU64_88_fields 0 b2 b3 b4 b5 b6 b7 b8 rest
                        simp only [↓reduceIte] at hm
                        exactU64_return a (136 :: 0 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest) consumed 9 remaining rest using hm
                      · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
                          intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                          change b1.toBitVec = 0#8
                          bv_bits
                        have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec)) ≠ 0#64 := by bv_bits
                        wp_steps
                        have hw : 8 < (136 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest : List UInt8).length := by simp
                        have hwideCmp : (BitVec.ofNat 64 (136 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest : List UInt8).length).ule 8#64 = false := by bv_arith
                        wp_steps
                        wp_conv_pre => rw [scalar_ro8_frame]
                        wp_step
                        wp_steps 8
                        have hm := exactU64_88_fields b1 b2 b3 b4 b5 b6 b7 b8 rest
                        simp only [hz, ↓reduceIte] at hm
                        exactU64_return a (136 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: rest) consumed 9 remaining rest using hm

end CaseStudies.AlloyRlp.Proofs
