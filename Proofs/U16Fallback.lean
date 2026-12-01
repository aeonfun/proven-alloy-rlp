module

public import CaseStudies.AlloyRlp.Proofs.U16

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def scalarCallPre32 [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 72#64) ↦₆₄ m.input) ∗
    ((m.sp - 64#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 56#64) 16 ∗ memRegion (m.sp - 40#64) 8 ∗
    memRegion m.output 32 ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    memRegion (m.sp - 112#64) 32 ∗ memRegion (m.sp - 80#64) 8 ∗
    memRegion (m.sp - 4096#64) 3984 ∗ alloyRlpMultiLib.dataInit rlpMpl


arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

theorem u16fallback_cross15 [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC15.rebase rlpPl15.base (fun _ => none)) rlpPl5.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarFallbackSpec 2 bytes)) := by
  have h := u16fallback_ok bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 5) rlpPl5.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarFallbackSpec 2 bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

macro "u16_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl15.base + 132#64 +
        (rlpPl15.ρ "alloy_rlp::decode::decode_integer_slow::<2>" - rlpPl15.base - 132#64) =
          rlpPl5.base := by
      have ha : rlpPl15.ρ "alloy_rlp::decode::decode_integer_slow::<2>" = rlpPl5.base :=
        u16Slow_address 15
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 56#64) 16 8 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64) 3984 40 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 4096#64 + 3984#64) 32 8 (by decide)]
    have hscratch : 4096 ≤ ($m).sp.toNat := by assumption
    have hcalleeStack : 32 ≤ (($m).sp - 80#64).toNat := by bv_arith
    refine SepWP.weaken_pre (P' := scalarCallPre32 $entry $m $bytes) (by
      simp only [scalarCallPre32, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [scalarCallPre32]
    wp_call (u16fallback_cross15 $bytes) ⟨($m).input, ($m).sp - 72#64, ($m).sp - 56#64, ($m).sp - 80#64⟩
    have hmodel : scalarFields (decodeU16 $bytes) =
        (0, 0, 0, scalarErrorCode (u8SlowTag $bytes)) :=
      scalar_fallback_fields 2 (by decide) $bytes $fallback
    have htag := (scalar_fallback_model 2 (by decide) $bytes $fallback).2
    have hcases : u8SlowTag $bytes = 0 ∨ u8SlowTag $bytes = 1 ∨ u8SlowTag $bytes = 2 ∨
        u8SlowTag $bytes = 3 ∨ u8SlowTag $bytes = 4 ∨ u8SlowTag $bytes = 5 ∨
        u8SlowTag $bytes = 6 ∨ u8SlowTag $bytes = 7 := by omega
    wp_conv_pre => rw [u8_data]
    have htable := u8_table_length
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      wp_steps
      u16_return using hmodel))

theorem u16_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC15.rebase rlpPl15.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u16")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU16 [] initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU16 []))).length by assumption).trans (fourWords_length _)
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
  have fallback : ScalarFallback 2 [] := trivial
  u16_fallback_finish a s0 [] using fallback
theorem u16_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ScalarFallback 2 (first :: tail)) :
    let prog := rlpPC15.rebase rlpPl15.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u16")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU16 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hf : 130 < first.toNat ∨
      129 ≤ first.toNat ∧ first.toNat ≤ 130 ∧ tail.length < first.toNat - 128 := fallback
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 :=
    (show initial.length = (fourWords (scalarFields (decodeU16 (first :: tail)))).length by assumption).trans (fourWords_length _)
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
  · have hlargeBV : (2#64).ult
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by bv_bits
    wp_steps
    u16_fallback_finish a s0 (first :: tail) using fallback
  · have hsmallBV : (2#64).ult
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
    u16_fallback_finish a s0 (first :: tail) using fallback

end CaseStudies.AlloyRlp.Proofs
