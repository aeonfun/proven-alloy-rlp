module

public import CaseStudies.AlloyRlp.Proofs.U64

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def scalarCallPre64 [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 88#64) ↦₆₄ m.input) ∗
    ((m.sp - 80#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 56#64) 16 ∗ memRegion (m.sp - 72#64) 16 ∗ memRegion (m.sp - 40#64) 8 ∗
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

theorem u64fallback_cross0 [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC0.rebase rlpPl0.base (fun _ => none)) rlpPl7.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarFallbackSpec 8 bytes)) := by
  have h := u64fallback_ok bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 7) rlpPl7.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarFallbackSpec 8 bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

macro "u64_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl0.base + 296#64 +
        (rlpPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" - rlpPl0.base - 296#64) =
          rlpPl7.base := by
      have ha : rlpPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" = rlpPl7.base :=
        u64Slow_address 0
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 72#64) 16 24 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 72#64 + 16#64) 16 8 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64) 3968 40 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64 + 3968#64) 32 8 (by decide)]
    have hscratch : 4096 ≤ ($m).sp.toNat := by assumption
    have hcalleeStack : 32 ≤ (($m).sp - 96#64).toNat := by bv_arith
    refine SepWP.weaken_pre (P' := scalarCallPre64 $entry $m $bytes) (by
      simp only [scalarCallPre64, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [scalarCallPre64]
    wp_call (u64fallback_cross0 $bytes) ⟨($m).input, ($m).sp - 88#64, ($m).sp - 56#64, ($m).sp - 96#64⟩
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
      u64_return using hmodel))

theorem u64_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (u64ModeSpec rlpMpl false [] initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ u64ModeArgs false [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [u64ModeArgs, decoderArgs])
  have hx1 := hargs (.x1, 0#64) (by simp [u64ModeArgs, decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [u64ModeArgs, decoderArgs])
  have hx3 := hargs (.gpr 3#5, 0#64) (by simp [u64ModeArgs, decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU64 []))).length by assumption).trans (fourWords_length _)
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
  have fallback : ScalarFallback 8 [] := trivial
  u64_fallback_finish a s0 [] using fallback
theorem u64_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ScalarFallback 8 (first :: tail)) :
    let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (u64ModeSpec rlpMpl false (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hf : 136 < first.toNat ∨
      129 ≤ first.toNat ∧ first.toNat ≤ 136 ∧ tail.length < first.toNat - 128 := fallback
  have hargs : ∀ rv ∈ u64ModeArgs false (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [u64ModeArgs, decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [u64ModeArgs, decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [u64ModeArgs, decoderArgs])
  have hx3 := hargs (.gpr 3#5, 0#64) (by simp [u64ModeArgs, decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU64 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
  rcases hf with hbig | ⟨hlo, hsmall, hshort⟩
  · have hlargeBV : (8#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by bv_bits
    wp_steps
    u64_fallback_finish a s0 (first :: tail) using fallback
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
    u64_fallback_finish a s0 (first :: tail) using fallback

end CaseStudies.AlloyRlp.Proofs
