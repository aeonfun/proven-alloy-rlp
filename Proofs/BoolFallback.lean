module

public import CaseStudies.AlloyRlp.Proofs.Bool

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def boolCallPre [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 72#64) ↦₆₄ m.input) ∗
    ((m.sp - 64#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 56#64) 16 ∗ memRegion (m.sp - 40#64) 8 ∗
    memRegion m.output 32 ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    memRegion (m.sp - 4096#64) 4024 ∗ alloyRlpMultiLib.dataInit rlpMpl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

macro "bool_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl11.base + 108#64 +
        (rlpPl11.ρ "alloy_rlp::decode::decode_integer_slow::<1>" - rlpPl11.base - 108#64) =
          rlpPl4.base := by
      have ha : rlpPl11.ρ "alloy_rlp::decode::decode_integer_slow::<1>" = rlpPl4.base :=
        u8Slow_address 11
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 56#64) 16 8 (by decide)]
    refine SepWP.weaken_pre (P' := boolCallPre $entry $m $bytes) (by
      simp only [boolCallPre, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [boolCallPre]
    wp_call (u8fallback_cross $bytes) (($m).input, ($m).sp - 72#64, ($m).sp - 56#64)
    have hmodel := bool_fallback_fields $bytes $fallback
    have htag := (u8_fallback_model $bytes $fallback).2
    have hcases : u8SlowTag $bytes = 0 ∨ u8SlowTag $bytes = 1 ∨ u8SlowTag $bytes = 2 ∨
        u8SlowTag $bytes = 3 ∨ u8SlowTag $bytes = 4 ∨ u8SlowTag $bytes = 5 ∨
        u8SlowTag $bytes = 6 ∨ u8SlowTag $bytes = 7 := by omega
    wp_conv_pre => rw [bool_data]
    have htable := bool_table_length
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      wp_steps
      bool_return using hmodel))

theorem bool_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : U8Fallback (first :: tail)) :
    let prog := rlpPC11.rebase rlpPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bool")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (boolDecodeSpec rlpMpl (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hf : 130 ≤ first.toNat ∨ first.toNat = 129 ∧ tail = [] := fallback
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (boolFields (first :: tail))).length by assumption).trans (fourWords_length _)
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
  rcases hf with hbig | ⟨hone, rfl⟩
  · have hne : (BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) != 1#32) = true := by bv_bits
    wp_steps
    bool_fallback_finish a s0 (first :: tail) using fallback
  · simp only [List.length_cons, List.length_nil]
    wp_steps
    bool_fallback_finish a s0 [first] using fallback

end CaseStudies.AlloyRlp.Proofs
