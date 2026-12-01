module

public import CaseStudies.AlloyRlp.Proofs.RlpNextFast

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNext
open Arm64 Arm64.Obj ProofLib

theorem slow_cross [RlpTierCPlaced] (bytes : List UInt8) :
    subroutine_ok (ntPC5.rebase ntPl5.base (fun _ => none)) ntPl0.base
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl (scalarFallbackSpec 8 bytes)) := by
  have hcl := subroutine_ok_mono_entails (u64fallback_ok bytes)
    (spec' := alloyRlpTierCMultiLib.withCodeLoaded tcMpl (scalarFallbackSpec 8 bytes))
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

theorem next_input_fold (p : BitVec 64) (first : UInt8) (tail : List UInt8) :
    pointsTo8RO p first.toBitVec ∗ pointsToBytesRO (p + 1#64) (tail.map UInt8.toBitVec) ⊢
      inputBytes p (first :: tail) := by
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  exact Entails.refl _

macro "next_fallback_finish " m:ident first:ident tail:ident " using " fallback:ident : tactic =>
  `(tactic| (
    have hcall : ntPl5.base + 240#64 + (ntPl0.base - ntPl5.base - 240#64) =
        ntPl0.base := by bv_lin
    simp only [hcall]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre =>
      rw [memRegion_split (($m).sp - 4096#64) 3984 32 (by decide),
        memRegion_split (($m).sp - 56#64) 16 8 (by decide)]
    have hscratch : 4096 ≤ ($m).sp.toNat := by assumption
    have hcalleeStack : 32 ≤ (($m).sp - 80#64).toNat := by bv_arith
    sep_frame_apply (SepWP.weaken_left (next_input_fold ($m).pointer $first $tail))
    wp_call (slow_cross ($first :: $tail))
      ⟨($m).pointer, ($m).sp - 72#64, ($m).sp - 56#64, ($m).sp - 80#64⟩
    have hmodel : scalarFields (decodeU64 ($first :: $tail)) =
        (0, 0, 0, scalarErrorCode (u8SlowTag ($first :: $tail))) :=
      scalar_fallback_fields 8 (by decide) ($first :: $tail) $fallback
    have htag := (scalar_fallback_model 8 (by decide) ($first :: $tail) $fallback).2
    have hcases : u8SlowTag ($first :: $tail) = 0 ∨ u8SlowTag ($first :: $tail) = 1 ∨
        u8SlowTag ($first :: $tail) = 2 ∨ u8SlowTag ($first :: $tail) = 3 ∨ u8SlowTag ($first :: $tail) = 4 ∨
        u8SlowTag ($first :: $tail) = 5 ∨ u8SlowTag ($first :: $tail) = 6 ∨ u8SlowTag ($first :: $tail) = 7 := by omega
    wp_conv_pre =>
      rw [next_data, memRegion_split (($m).sp - 72#64) 8 8 (by decide)]
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [next_data]
      next_return_model $m using hmodel
      rw [memRegion_split_sub ($m).sp 4096 3984 112,
        memRegion_split_sub ($m).sp 112 32 80,
        memRegion_split_sub ($m).sp 80 8 72,
        memRegion_split_sub ($m).sp 72 8 64,
        memRegion_split_sub ($m).sp 64 8 56,
        memRegion_split_sub ($m).sp 56 8 48,
        memRegion_split_sub ($m).sp 48 8 40,
        memRegion_split_sub ($m).sp 40 8 32,
        memRegion_split_sub ($m).sp 32 8 24,
        memRegion_split_sub ($m).sp 24 8 16,
        memRegion_split_sub ($m).sp 16 8 8]
      wp_done))

theorem next_empty [RlpTierCPlaced] (initial : List UInt8) :
    let prog := ntPC5.rebase ntPl5.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_get_next_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl (rlpNextSpec tcMpl [] initial)) := by
  dsimp only
  wp_entry
  have hx0 : s0.readReg64 .x0 = a.cursor := by assumption
  have hx1 : s0.readReg64 .x1 = a.output := by assumption
  have hn : ([] : List UInt8).length = 0 := rfl
  next_setup a ([] : List UInt8) initial
  simp only [nextFieldsModel, ↓reduceIte, List.length_nil, Nat.sub_zero,
    inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  rw [← outputWords_fourWords]
  simp only [outputWords]
  wp_steps
  repeat' (wp_step; wp_steps)
  next_restore a

theorem next_fallback [RlpTierCPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ScalarFallback 8 (first :: tail)) :
    let prog := ntPC5.rebase ntPl5.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_get_next_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (rlpNextSpec tcMpl (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hx0 : s0.readReg64 .x0 = a.cursor := by assumption
  have hx1 : s0.readReg64 .x1 = a.output := by assumption
  have hf : 136 < first.toNat ∨
      129 ≤ first.toNat ∧ first.toNat ≤ 136 ∧ tail.length < first.toNat - 128 := fallback
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  have hb : first.toBitVec.getLsbD 7 = true := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_true (by omega)
  have hmask : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) ≠ 0#32 := by
    bv_bits
  next_setup a (first :: tail) initial
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  rcases hf with hbig | ⟨hlo, hsmall, hshort⟩
  · have hlargeBV : (8#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by bv_bits
    wp_steps
    next_fallback_finish a first tail using fallback
  · have hsmallBV : (8#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by bv_bits
    have hmaskval : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
        BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
    have hlen : (first :: tail).length = tail.length + 1 := rfl
    have htrunc : (BitVec.ofNat 64 (tail.length + 1)).ule
        (BitVec.ofNat 64 (first.toNat - 128)) = true := by bv_arith
    wp_steps
    next_fallback_finish a first tail using fallback

end CaseStudies.AlloyRlp.Proofs.TCNext
