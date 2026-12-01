module

public import CaseStudies.AlloyRlp.Proofs.RlpNextModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNext
open Arm64 Arm64.Obj ProofLib

-- Enumerate the guarded wide loads and the byte-loop tails of the actual cursor code.
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

macro "next_setup " m:ident bytes:term:max initial:ident : tactic =>
  `(tactic| (
    have hlen : ($initial).length = 32 := by assumption
    have hbound : ($bytes).length < 2^64 := by omega
    have hsp : 4096 ≤ ($m).sp.toNat := by change scratchBytes ≤ _; assumption
    simp only [scratchBytes, next_fields, rlpNextRemaining, next_advance,
      List.length_drop, TCNew.cursorRecord_bytes, BitVec.ofNat_add, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    sep_frame_apply (SepWP.weaken_left
      (show pointsToBytes ($m).output (($initial).map UInt8.toBitVec) ⊢
        memRegion ($m).output 32 from by
        simpa only [List.length_map, hlen] using
          pointsToBytes_entails_memRegion ($m).output (($initial).map UInt8.toBitVec)))
    sep_frame_apply (SepWP.weaken_left (region32_words ($m).output))
    wp_conv_pre =>
      rw [memRegion_split_sub ($m).sp 4096 4016 80,
        memRegion_split_sub ($m).sp 80 8 72, memRegion_split_sub ($m).sp 72 8 64,
        memRegion_split_sub ($m).sp 64 8 56, memRegion_split_sub ($m).sp 56 24 32]
      simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    iterate 7 (apply SepWP.exists_elim; intro)
    wp_conv_pre => simp only [outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
    ))

macro "next_restore " m:ident : tactic =>
  `(tactic| (
    rw [memRegion_split_sub ($m).sp 4096 4016 80,
      memRegion_split_sub ($m).sp 80 8 72, memRegion_split_sub ($m).sp 72 8 64,
      memRegion_split_sub ($m).sp 64 8 56, memRegion_split_sub ($m).sp 56 24 32,
      memRegion_split_sub ($m).sp 32 8 24, memRegion_split_sub ($m).sp 24 8 16,
      memRegion_split_sub ($m).sp 16 8 8]
    wp_done))

macro "next_return_model " _m:ident " using " model:ident : tactic =>
  `(tactic| (
    simp only [Bool.false_eq_true, ↓reduceIte, nextFieldsModel,
      List.cons_ne_nil, $model:ident, Nat.reduceEqDiff]
    rw [← outputWords_fourWords]
    simp only [outputWords, inputBytes, List.map_cons, pointsToBytesRO_cons]
    try simp only [byte_zext, BitVec.or_zero, fold_byte_nat,
      u64_wide_1, u64_wide_2, u64_wide_3, u64_wide_4,
      u64_wide_5, u64_wide_6, u64_wide_7, u64_wide_8]
    try simp only [next_clz_byte, next_clz_2, next_clz_3, next_clz_4,
      next_clz_5, next_clz_6, next_clz_7, next_clz_8]
    wp_steps
    repeat' (wp_step; wp_steps)
    try simp (disch := assumption) only [next_count_byte_hi, next_count_2, next_count_3, next_count_4,
      next_count_5, next_count_6, next_count_7, next_count_8]
    wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
      pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    ))

macro "next_return " m:ident " using " model:ident : tactic =>
  `(tactic| (next_return_model $m using $model; next_restore $m))
theorem next_fast [RlpTierCPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 8 (first :: tail)) :
    let prog := ntPC5.rebase ntPl5.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_get_next_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (rlpNextSpec tcMpl (first :: tail) initial)) := by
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
  have hx0 : s0.readReg64 .x0 = a.cursor := by assumption
  have hx1 : s0.readReg64 .x1 = a.output := by assumption
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  next_setup a (first :: tail) initial
  wp_steps
  repeat' (wp_step; wp_steps)
  by_cases hp : first.toNat < 128
  · have hb : first.toBitVec.getLsbD 7 = false := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_false (by omega)
    simp only [hb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    wp_steps
    have hm := u64_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      next_return a using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      next_return a using hm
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
      have hm := u64_80_fields tail
      next_return a using hm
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
          have hm := u64_81_fields b1 rest
          simp only [hs, ↓reduceIte] at hm
          next_return a using hm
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
                          wp_steps
                          have hm := u64_81_fields b1 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: extra7 :: rest)
                          simp only [hs, ↓reduceIte] at hm
                          next_return a using hm
          · have hwideCmp : (BitVec.ofNat 64 (129 :: b1 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
            wp_steps
            have hm := u64_81_fields b1 rest
            simp only [hs, ↓reduceIte] at hm
            next_return a using hm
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
            have hm := u64_82_fields 0 b2 rest
            simp only [↓reduceIte] at hm
            next_return a using hm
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
                          wp_steps
                          have hm := u64_82_fields b1 b2 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
            · have hwideCmp : (BitVec.ofNat 64 (130 :: b1 :: b2 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
              wp_steps
              have hm := u64_82_fields b1 b2 rest
              simp only [hz, ↓reduceIte] at hm
              next_return a using hm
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
              have hm := u64_83_fields 0 b2 b3 rest
              simp only [↓reduceIte] at hm
              next_return a using hm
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
                          wp_steps
                          have hm := u64_83_fields b1 b2 b3 (extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
              · have hwideCmp : (BitVec.ofNat 64 (131 :: b1 :: b2 :: b3 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                wp_steps
                have hm := u64_83_fields b1 b2 b3 rest
                simp only [hz, ↓reduceIte] at hm
                next_return a using hm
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
                have hm := u64_84_fields 0 b2 b3 b4 rest
                simp only [↓reduceIte] at hm
                next_return a using hm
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
                          wp_steps
                          have hm := u64_84_fields b1 b2 b3 b4 (extra1 :: extra2 :: extra3 :: extra4 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
                · have hwideCmp : (BitVec.ofNat 64 (132 :: b1 :: b2 :: b3 :: b4 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                  wp_steps
                  have hm := u64_84_fields b1 b2 b3 b4 rest
                  simp only [hz, ↓reduceIte] at hm
                  next_return a using hm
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
                  have hm := u64_85_fields 0 b2 b3 b4 b5 rest
                  simp only [↓reduceIte] at hm
                  next_return a using hm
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
                          wp_steps
                          have hm := u64_85_fields b1 b2 b3 b4 b5 (extra1 :: extra2 :: extra3 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
                  · have hwideCmp : (BitVec.ofNat 64 (133 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                    wp_steps
                    have hm := u64_85_fields b1 b2 b3 b4 b5 rest
                    simp only [hz, ↓reduceIte] at hm
                    next_return a using hm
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
                    have hm := u64_86_fields 0 b2 b3 b4 b5 b6 rest
                    simp only [↓reduceIte] at hm
                    next_return a using hm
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
                          wp_steps
                          have hm := u64_86_fields b1 b2 b3 b4 b5 b6 (extra1 :: extra2 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
                    · have hwideCmp : (BitVec.ofNat 64 (134 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                      wp_steps
                      have hm := u64_86_fields b1 b2 b3 b4 b5 b6 rest
                      simp only [hz, ↓reduceIte] at hm
                      next_return a using hm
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
                      have hm := u64_87_fields 0 b2 b3 b4 b5 b6 b7 rest
                      simp only [↓reduceIte] at hm
                      next_return a using hm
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
                          wp_steps
                          have hm := u64_87_fields b1 b2 b3 b4 b5 b6 b7 (extra1 :: rest)
                          simp only [hz, ↓reduceIte] at hm
                          next_return a using hm
                      · have hwideCmp : (BitVec.ofNat 64 (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                        wp_steps
                        have hm := u64_87_fields b1 b2 b3 b4 b5 b6 b7 rest
                        simp only [hz, ↓reduceIte] at hm
                        next_return a using hm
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
                        have hm := u64_88_fields 0 b2 b3 b4 b5 b6 b7 b8 rest
                        simp only [↓reduceIte] at hm
                        next_return a using hm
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
                        wp_steps
                        have hm := u64_88_fields b1 b2 b3 b4 b5 b6 b7 b8 rest
                        simp only [hz, ↓reduceIte] at hm
                        next_return a using hm

end CaseStudies.AlloyRlp.Proofs.TCNext
