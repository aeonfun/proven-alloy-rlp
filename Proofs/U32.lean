module

public import CaseStudies.AlloyRlp.Proofs.U32Slow
public import CaseStudies.AlloyRlp.Proofs.U32Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

macro "u32_return " "using " model:ident : tactic =>
  `(tactic| (
    simp only [$model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => try simp only [byte_zext]
    wp_conv_pre => try simp only [u32_loop_1, u32_loop_2, u32_loop_3,
      u32_wide_1, u32_wide_2, u32_wide_3, u32_wide_4,
      scalar_consumed, u16_consumed_two, u16_consumed_three, u32_consumed_four, u32_consumed_five]
    wp_conv_pre => try simp only [pointsTo32RO_eq_pointsToBytesRO, unpack32_pack32,
      pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    wp_done))
theorem u32_fast [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 4 (first :: tail)) :
    let prog := rlpPC16.rebase rlpPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU32 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hsmall : first.toNat ≤ 132 := by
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
    (show initial.length = (fourWords (scalarFields (decodeU32 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
    have hm := u32_literal_fields first tail hp
    by_cases hz : first = 0
    · subst first
      simp only [↓reduceIte] at hm
      wp_steps
      u32_return using hm
    · have hnz : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 0#32 := by
        intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 0#8
        bv_arith
      simp only [hz, ↓reduceIte] at hm
      wp_steps
      u32_return using hm
  · have hb : first.toBitVec.getLsbD 7 = true := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      exact decide_eq_true (by omega)
    simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 ∨ first.toNat = 131 ∨ first.toNat = 132 := by omega
    rcases hcases with h80 | h81 | h82 | h83 | h84
    · have he : first = 128 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 128#8
        bv_arith
      subst first
      wp_steps
      have hm := u32_80_fields tail
      u32_return using hm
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
        try simp only [show UInt8.toBitVec 129 = 129#8 from rfl]
        have hlenFit : 1 < (129 :: second :: rest : List UInt8).length := by simp
        have hfits : (BitVec.ofNat 64 (129 :: second :: rest : List UInt8).length).ule 1#64 = false := by bv_arith
        wp_steps
        have hsv : second.toBitVec.toNat = second.toNat := rfl
        by_cases hs : second.toNat < 128
        · have hsb : second.toBitVec.getLsbD 7 = false := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_false (by omega)
          try simp only [hsb, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          wp_steps
          have hm := u32_81_fields second rest
          simp only [hs, ↓reduceIte] at hm
          u32_return using hm
        · have hsb : second.toBitVec.getLsbD 7 = true := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            exact decide_eq_true (by omega)
          try simp only [hsb, beq_self_eq_true, ↓reduceIte]
          by_cases hw : 4 < (129 :: second :: rest : List UInt8).length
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
                  have hwideBV : (4#64).ult (BitVec.ofNat 64 (129 :: second :: extra1 :: extra2 :: extra3 :: rest : List UInt8).length) = true := by bv_arith
                  have hwideCmp : (BitVec.ofNat 64 (129 :: second :: extra1 :: extra2 :: extra3 :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
                  wp_steps
                  wp_conv_pre => rw [scalar_ro4_frame]
                  wp_step
                  wp_steps
                  have hm := u32_81_fields second (extra1 :: extra2 :: extra3 :: rest)
                  simp only [hs, ↓reduceIte] at hm
                  u32_return using hm
          · have hwideBV : (4#64).ult (BitVec.ofNat 64 (129 :: second :: rest : List UInt8).length) = false := by bv_arith
            wp_steps
            have hm := u32_81_fields second rest
            simp only [hs, ↓reduceIte] at hm
            u32_return using hm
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
          try simp only [show UInt8.toBitVec 130 = 130#8 from rfl]
          have hlenFit : 2 < (130 :: second :: third :: rest : List UInt8).length := by simp
          have hfits : (BitVec.ofNat 64 (130 :: second :: third :: rest : List UInt8).length).ule 2#64 = false := by bv_arith
          wp_steps
          by_cases hz : second = 0
          · subst second
            wp_steps
            have hm := u32_82_fields 0 third rest
            simp only [↓reduceIte] at hm
            u32_return using hm
          · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec) ≠ 0#32 := by
              intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
              change second.toBitVec = 0#8
              bv_bits
            have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec)) ≠ 0#64 := by bv_bits
            wp_steps
            by_cases hw : 4 < (130 :: second :: third :: rest : List UInt8).length
            ·
              have hrest : 2 ≤ rest.length := by simp only [List.length_cons] at hw; omega
              cases rest with
              | nil => simp at hrest
              | cons extra1 rest =>
                cases rest with
                | nil => simp at hrest
                | cons extra2 rest =>
                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
                  have hwideBV : (4#64).ult (BitVec.ofNat 64 (130 :: second :: third :: extra1 :: extra2 :: rest : List UInt8).length) = true := by bv_arith
                  have hwideCmp : (BitVec.ofNat 64 (130 :: second :: third :: extra1 :: extra2 :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
                  wp_steps
                  wp_conv_pre => rw [scalar_ro4_frame]
                  wp_step
                  wp_steps
                  have hm := u32_82_fields second third (extra1 :: extra2 :: rest)
                  simp only [hz, ↓reduceIte] at hm
                  u32_return using hm
            · have hwideBV : (4#64).ult (BitVec.ofNat 64 (130 :: second :: third :: rest : List UInt8).length) = false := by bv_arith
              wp_steps
              have hm := u32_82_fields second third rest
              simp only [hz, ↓reduceIte] at hm
              u32_return using hm
    · have he : first = 131 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 131#8
        bv_arith
      subst first
      have htail : 3 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons second rest =>
        cases rest with
        | nil => simp at htail
        | cons third rest =>
          cases rest with
          | nil => simp at htail
          | cons fourth rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
            try simp only [show UInt8.toBitVec 131 = 131#8 from rfl]
            have hlenFit : 3 < (131 :: second :: third :: fourth :: rest : List UInt8).length := by simp
            have hfits : (BitVec.ofNat 64 (131 :: second :: third :: fourth :: rest : List UInt8).length).ule 3#64 = false := by bv_arith
            wp_steps
            by_cases hz : second = 0
            · subst second
              wp_steps
              have hm := u32_83_fields 0 third fourth rest
              simp only [↓reduceIte] at hm
              u32_return using hm
            · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec) ≠ 0#32 := by
                intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                change second.toBitVec = 0#8
                bv_bits
              have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec)) ≠ 0#64 := by bv_bits
              wp_steps
              by_cases hw : 4 < (131 :: second :: third :: fourth :: rest : List UInt8).length
              ·
                have hrest : 1 ≤ rest.length := by simp only [List.length_cons] at hw; omega
                cases rest with
                | nil => simp at hrest
                | cons extra1 rest =>
                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                  have hwideBV : (4#64).ult (BitVec.ofNat 64 (131 :: second :: third :: fourth :: extra1 :: rest : List UInt8).length) = true := by bv_arith
                  have hwideCmp : (BitVec.ofNat 64 (131 :: second :: third :: fourth :: extra1 :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
                  wp_steps
                  wp_conv_pre => rw [scalar_ro4_frame]
                  wp_step
                  wp_steps
                  have hm := u32_83_fields second third fourth (extra1 :: rest)
                  simp only [hz, ↓reduceIte] at hm
                  u32_return using hm
              · have hwideBV : (4#64).ult (BitVec.ofNat 64 (131 :: second :: third :: fourth :: rest : List UInt8).length) = false := by bv_arith
                wp_steps
                have hm := u32_83_fields second third fourth rest
                simp only [hz, ↓reduceIte] at hm
                u32_return using hm
    · have he : first = 132 := by
        apply UInt8.eq_iff_toBitVec_eq.mpr
        change first.toBitVec = 132#8
        bv_arith
      subst first
      have htail : 4 ≤ tail.length := hfit (by decide)
      cases tail with
      | nil => simp at htail
      | cons second rest =>
        cases rest with
        | nil => simp at htail
        | cons third rest =>
          cases rest with
          | nil => simp at htail
          | cons fourth rest =>
            cases rest with
            | nil => simp at htail
            | cons fifth rest =>
              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons, List.map_cons, pointsToBytesRO_cons]
              try simp only [show UInt8.toBitVec 132 = 132#8 from rfl]
              have hlenFit : 4 < (132 :: second :: third :: fourth :: fifth :: rest : List UInt8).length := by simp
              have hfits : (BitVec.ofNat 64 (132 :: second :: third :: fourth :: fifth :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
              wp_steps
              by_cases hz : second = 0
              · subst second
                wp_steps
                have hm := u32_84_fields 0 third fourth fifth rest
                simp only [↓reduceIte] at hm
                u32_return using hm
              · have hnz : BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec) ≠ 0#32 := by
                  intro he; apply hz; apply UInt8.eq_iff_toBitVec_eq.mpr
                  change second.toBitVec = 0#8
                  bv_bits
                have hnz64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 second.toBitVec)) ≠ 0#64 := by bv_bits
                wp_steps
                have hw : 4 < (132 :: second :: third :: fourth :: fifth :: rest : List UInt8).length := by simp
                have hwideBV : (4#64).ult (BitVec.ofNat 64 (132 :: second :: third :: fourth :: fifth :: rest : List UInt8).length) = true := by bv_arith
                have hwideCmp : (BitVec.ofNat 64 (132 :: second :: third :: fourth :: fifth :: rest : List UInt8).length).ule 4#64 = false := by bv_arith
                wp_steps
                wp_conv_pre => rw [scalar_ro4_frame]
                wp_step
                wp_steps
                have hm := u32_84_fields second third fourth fifth rest
                simp only [hz, ↓reduceIte] at hm
                u32_return using hm

end CaseStudies.AlloyRlp.Proofs
