module

public import CaseStudies.AlloyRlp.Proofs.Array20

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def array20CallPre [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 112#64) ↦₆₄ m.input) ∗
    ((m.sp - 104#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 96#64) 16 ∗ memRegion (m.sp - 80#64) 48 ∗
    memRegion m.output 48 ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    memRegion (m.sp - 4096#64) 3984 ∗ alloyRlpMultiLib.dataInit rlpMpl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] arraySlowTag

theorem array20fallback_cross9 [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC9.rebase rlpPl9.base (fun _ => none)) rlpPl1.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayFallbackSpec 20 bytes)) := by
  have h := array20fallback_ok bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 1) rlpPl1.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayFallbackSpec 20 bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

macro "array20_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl9.base + 84#64 +
        (rlpPl9.ρ "alloy_rlp::decode::decode_array_slow::<20>" - rlpPl9.base - 84#64) =
          rlpPl1.base := by
      have ha : rlpPl9.ρ "alloy_rlp::decode::decode_array_slow::<20>" = rlpPl1.base :=
        array20Slow_address 9
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 96#64) 16 48 (by decide)]
    refine SepWP.weaken_pre (P' := array20CallPre $entry $m $bytes) (by
      simp only [array20CallPre, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [array20CallPre]
    wp_call (array20fallback_cross9 $bytes) ⟨($m).input, ($m).sp - 112#64, ($m).sp - 96#64⟩
    have hmodel : arrayFields (decodeArray20 $bytes) =
        (List.replicate 32 0, 0, scalarErrorCode (arraySlowTag $bytes)) :=
      array_fallback_fields 20 (by decide) $bytes $fallback
    have htag := (array_fallback_model 20 (by decide) $bytes $fallback).2
    have hcases : arraySlowTag $bytes = 0 ∨ arraySlowTag $bytes = 1 ∨ arraySlowTag $bytes = 2 ∨
        arraySlowTag $bytes = 3 ∨ arraySlowTag $bytes = 4 ∨ arraySlowTag $bytes = 5 ∨
        arraySlowTag $bytes = 6 ∨ arraySlowTag $bytes = 7 := by omega
    wp_conv_pre => rw [memRegion_split (($m).sp - 80#64) 16 32 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 80#64 + 16#64) 8 24 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 80#64 + 16#64 + 8#64) 8 16 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 80#64 + 16#64 + 8#64 + 8#64) 8 8 (by decide)]
    wp_conv_pre => rw [memRegion_split ($m).output 8 40 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 8#64) 8 32 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 8#64 + 8#64) 8 24 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 8#64 + 8#64 + 8#64) 8 16 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    wp_conv_pre => rw [u8_data]
    have htable := u8_table_length
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      simp only [hmodel, array_error_output, scratchBytes, inputBytes, u8_data,
        List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split_sub ($m).sp 4096 3984 112]
      rw [memRegion_split_sub ($m).sp 112 16 96]
      rw [memRegion_split_sub ($m).sp 96 1 95]
      rw [memRegion_split_sub ($m).sp 95 7 88]
      rw [memRegion_split_sub ($m).sp 88 8 80]
      rw [memRegion_split_sub ($m).sp 80 16 64]
      rw [memRegion_split_sub ($m).sp 64 8 56]
      rw [memRegion_split_sub ($m).sp 56 8 48]
      rw [memRegion_split_sub ($m).sp 48 8 40]
      rw [memRegion_split_sub ($m).sp 40 8 32]
      rw [memRegion_split_sub ($m).sp 32 8 24]
      rw [memRegion_split_sub ($m).sp 24 8 16]
      rw [memRegion_split_sub ($m).sp 16 8 8]
      wp_done))

theorem array20_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC9.rebase rlpPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_array20")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeArray20 [] initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 ([] : List UInt8).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeArray20 []))).length by assumption).trans
      (arrayRecord_decode_length 20 (by decide) _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 48 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons,
    List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  have fallback : ArrayFallback 20 [] := trivial
  wp_cut_codeLoaded
  wp_steps
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_steps
  array20_fallback_finish a s0 [] using fallback

theorem array20_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ArrayFallback 20 (first :: tail)) :
    let prog := rlpPC9.rebase rlpPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_array20")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeArray20 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 ((first :: tail) : List UInt8).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeArray20 (first :: tail)))).length by assumption).trans
      (arrayRecord_decode_length 20 (by decide) _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 48 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons,
    List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  have hbound : (first :: tail).length < 2^64 := by omega
  have hnonempty : 0 < (first :: tail).length := by simp
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  wp_cut_codeLoaded
  wp_steps
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_steps
  by_cases hfit : 21 ≤ (first :: tail).length
  · have hguard : ConditionHolds .HI
        (addsPState64 (BitVec.ofNat 64 (first :: tail).length - 21#64) 21#64) = false := by
      rw [conditionHolds_hi_addsPState64]; bv_arith
    have hneq : first.toNat ≠ 148 := by
      change first.toNat ≠ 148 ∨ tail.length < 20 at fallback
      have hl : (first :: tail).length = tail.length + 1 := rfl
      omega
    have hneqBV : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 148#32 := by bv_arith
    wp_steps
    array20_fallback_finish a s0 (first :: tail) using fallback
  · have hguard : ConditionHolds .HI
        (addsPState64 (BitVec.ofNat 64 (first :: tail).length - 21#64) 21#64) = true := by
      rw [conditionHolds_hi_addsPState64]; bv_arith
    wp_steps
    array20_fallback_finish a s0 (first :: tail) using fallback

end CaseStudies.AlloyRlp.Proofs
