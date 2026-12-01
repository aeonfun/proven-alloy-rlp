module

public import CaseStudies.AlloyRlp.Proofs.NonZeroLiteral

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem nz_87 [NonZeroPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 8 (first :: tail)) (h87 : first.toNat = 135) :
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
  have he : first = 135 := by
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
                  nz_return using hm
                · have hfirstNat : b1.toNat ≠ 0 := by
                    intro he
                    apply hz
                    apply UInt8.eq_iff_toBitVec_eq.mpr
                    exact BitVec.eq_of_toNat_eq he
                  have hnz : BitVec.truncate 32 (BitVec.signExtend 64 b1.toBitVec) ≠ 0#32 := by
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
                      nz_return using hm
                  · have hwideCmp : (BitVec.ofNat 64 (135 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest : List UInt8).length).ule 8#64 = true := by bv_arith
                    wp_steps
                    have hm := u64_87_fields b1 b2 b3 b4 b5 b6 b7 rest
                    simp only [hz, ↓reduceIte] at hm
                    nz_return using hm

end CaseStudies.AlloyRlp.Proofs
