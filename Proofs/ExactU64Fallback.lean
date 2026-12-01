module

public import CaseStudies.AlloyRlp.Proofs.ExactU64

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def exactScalarCallPre64 [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 88#64) ↦₆₄ m.input) ∗
    ((m.sp - 80#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    ((m.sp - 72#64) ↦₆₄ m.input) ∗
    ((m.sp - 64#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 56#64) 16 ∗ memRegion (m.sp - 40#64) 8 ∗
    memRegion m.output 32 ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    memRegion (m.sp - 128#64) 32 ∗ memRegion (m.sp - 96#64) 8 ∗
    memRegion (m.sp - 4096#64) 3968 ∗ alloyRlpMultiLib.dataInit rlpMpl
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

macro "exactU64_error_return " m:ident " using " model:ident : tactic =>
  `(tactic| (
    simp only [↓reduceIte, $model:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons, u8_data]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub ($m).sp 4096 3968 128]
    rw [memRegion_split_sub ($m).sp 128 32 96]
    rw [memRegion_split_sub ($m).sp 96 8 88]
    rw [memRegion_split_sub ($m).sp 88 8 80]
    rw [memRegion_split_sub ($m).sp 80 8 72]
    rw [memRegion_split_sub ($m).sp 72 16 56]
    rw [memRegion_split_sub ($m).sp 56 8 48]
    rw [memRegion_split_sub ($m).sp 48 8 40]
    rw [memRegion_split_sub ($m).sp 40 8 32]
    rw [memRegion_split_sub ($m).sp 32 8 24]
    rw [memRegion_split_sub ($m).sp 24 8 16]
    rw [memRegion_split_sub ($m).sp 16 8 8]
    wp_done))
macro "exactU64_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl0.base + 176#64 +
        (rlpPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" - rlpPl0.base - 176#64) =
          rlpPl7.base := by
      have ha : rlpPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" = rlpPl7.base :=
        u64Slow_address 0
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 72#64 + 8#64 + 8#64) 16 8 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64) 3968 40 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64 + 3968#64) 32 8 (by decide)]
    have hscratch : 4096 ≤ ($m).sp.toNat := by assumption
    have hcalleeStack : 32 ≤ (($m).sp - 96#64).toNat := by bv_arith
    refine SepWP.weaken_pre (P' := exactScalarCallPre64 $entry $m $bytes) (by
      simp only [exactScalarCallPre64, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [exactScalarCallPre64]
    wp_call (u64fallback_cross0 $bytes) ⟨($m).input, ($m).sp - 72#64, ($m).sp - 56#64, ($m).sp - 96#64⟩
    have hmodel : scalarFields (decodeU64 $bytes) =
        (0, 0, 0, scalarErrorCode (u8SlowTag $bytes)) :=
      scalar_fallback_fields 8 (by decide) $bytes $fallback
    have htag := (scalar_fallback_model 8 (by decide) $bytes $fallback).2
    have hcases : u8SlowTag $bytes = 0 ∨ u8SlowTag $bytes = 1 ∨ u8SlowTag $bytes = 2 ∨
        u8SlowTag $bytes = 3 ∨ u8SlowTag $bytes = 4 ∨ u8SlowTag $bytes = 5 ∨
        u8SlowTag $bytes = 6 ∨ u8SlowTag $bytes = 7 := by omega
    wp_conv_pre => rw [u8_data]
    have htable := u8_table_length
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      wp_steps
      have hmodelExact := exact_scalar_fields decodeU64 $bytes
      simp only [hmodel, exactScalarFields, ↓reduceIte] at hmodelExact
      change scalarFields (decodeExactU64 $bytes) = _ at hmodelExact
      exactU64_error_return $m using hmodelExact))

theorem exactU64_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (u64ModeSpec rlpMpl true [] initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ u64ModeArgs true [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [u64ModeArgs, decoderArgs])
  have hx1 := hargs (.x1, 0#64) (by simp [u64ModeArgs, decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [u64ModeArgs, decoderArgs])
  have hx3 := hargs (.gpr 3#5, 1#64) (by simp [u64ModeArgs, decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeExactU64 []))).length by assumption).trans (fourWords_length _)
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
  wp_conv_pre => rw [memRegion_split (a.sp - 72#64) 8 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 72#64 + 8#64) 8 24 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  have fallback : ScalarFallback 8 [] := trivial
  exactU64_fallback_finish a s0 [] using fallback
theorem exactU64_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ScalarFallback 8 (first :: tail)) :
    let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (u64ModeSpec rlpMpl true (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hf : 136 < first.toNat ∨
      129 ≤ first.toNat ∧ first.toNat ≤ 136 ∧ tail.length < first.toNat - 128 := fallback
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
  have hb : first.toBitVec.getLsbD 7 = true := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_true (by omega)
  have hmask : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) ≠ 0#32 := by bv_bits
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_cut_codeLoaded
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
  rcases hf with hbig | ⟨hlo, hsmall, hshort⟩
  · have hlargeBV : (8#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by bv_bits
    wp_steps
    exactU64_fallback_finish a s0 (first :: tail) using fallback
  · have hsmallBV : (8#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by bv_bits
    have hmaskval : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
        BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
    have hlen : (first :: tail).length = tail.length + 1 := rfl
    have htrunc : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by
      rw [hmaskval]; bv_arith
    have htruncNorm : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.ofNat 64 (first.toNat - 128)) = true := by
      rw [← hmaskval]; exact htrunc
    rw [hlen] at htruncNorm
    simp only [hsmallBV, Bool.false_eq_true, ↓reduceIte]
    wp_steps
    try simp only [htruncNorm, ↓reduceIte]
    wp_steps
    exactU64_fallback_finish a s0 (first :: tail) using fallback

end CaseStudies.AlloyRlp.Proofs
