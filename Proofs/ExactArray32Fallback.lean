module

public import CaseStudies.AlloyRlp.Proofs.ExactArray32

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def exactArray32CallPre [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗
    ((m.sp - 160#64) ↦₆₄ m.input) ∗
    ((m.sp - 152#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion (m.sp - 144#64) 64 ∗ memRegion (m.sp - 80#64) 16 ∗
    memRegion (m.sp - 64#64) 32 ∗ memRegion m.output 48 ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    memRegion (m.sp - 4096#64) 3936 ∗ alloyRlpMultiLib.dataInit rlpMpl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] arraySlowTag
theorem exactArray32fallback_cross12 [RlpPlaced] (bytes : List UInt8) :
    subroutine_ok (rlpPC12.rebase rlpPl12.base (fun _ => none)) rlpPl2.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayFallbackSpec 32 bytes)) := by
  have h := array32fallback_ok bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 2) rlpPl2.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayFallbackSpec 32 bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

macro "exactArray32_fallback_finish " m:ident entry:ident bytes:term " using " fallback:ident : tactic =>
  `(tactic| (
    have ht : rlpPl12.base + 84#64 +
        (rlpPl12.ρ "alloy_rlp::decode::decode_array_slow::<32>" - rlpPl12.base - 84#64) =
          rlpPl2.base := by
      have ha : rlpPl12.ρ "alloy_rlp::decode::decode_array_slow::<32>" = rlpPl2.base :=
        array32Slow_address 12
      rw [ha]; bv_lin
    simp only [ht]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64) 64 48 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64 + 64#64) 16 32 (by decide)]
    refine SepWP.weaken_pre (P' := exactArray32CallPre $entry $m $bytes) (by
      simp only [exactArray32CallPre, inputBytes, List.map_cons, pointsToBytesRO_cons,
        List.map_nil, pointsToBytesRO_nil, sepConj_emp, emp_sepConj]
      sep_entail) ?_
    wp_conv_pre => dsimp only [exactArray32CallPre]
    wp_call (exactArray32fallback_cross12 $bytes) ⟨($m).input, ($m).sp - 160#64, ($m).sp - 80#64⟩
    have hmodel := exactArray32_fallback_fields $bytes $fallback
    have htag := (array_fallback_model 32 (by decide) $bytes $fallback).2
    have hcases : arraySlowTag $bytes = 0 ∨ arraySlowTag $bytes = 1 ∨ arraySlowTag $bytes = 2 ∨
        arraySlowTag $bytes = 3 ∨ arraySlowTag $bytes = 4 ∨ arraySlowTag $bytes = 5 ∨
        arraySlowTag $bytes = 6 ∨ arraySlowTag $bytes = 7 := by omega
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64) 7 57 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64 + 7#64) 25 32 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64 + 7#64 + 25#64) 8 24 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64 + 7#64 + 25#64 + 8#64) 8 16 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).sp - 144#64 + 7#64 + 25#64 + 8#64 + 8#64) 1 15 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output) 7 41 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 7#64) 8 33 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 7#64 + 8#64) 8 25 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 7#64 + 8#64 + 8#64) 8 17 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 7#64 + 8#64 + 8#64 + 8#64) 1 16 (by decide)]
    wp_conv_pre => rw [memRegion_split (($m).output + 7#64 + 8#64 + 8#64 + 8#64 + 1#64) 8 8 (by decide)]
    simp only [memRegion_eight, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    apply SepWP.memRegion_bytes (($m).sp - 144#64) 7
    intro temp7 htemp7
    apply SepWP.memRegion_bytes ($m).output 7
    intro out7 hout7
    wp_conv_pre => rw [u8_data]
    have htable := u8_table_length
    rcases hcases with ht | ht | ht | ht | ht | ht | ht | ht
    all_goals
      simp only [ht, scalarErrorCode] at hmodel ⊢
      simp only [hmodel, exact_array_error_output, scratchBytes, inputBytes, u8_data,
        List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
      wp_steps
      repeat' (wp_step; wp_steps)
      simp only [exact_overlap7_rev _ htemp7, exact_overlap7 _ hout7,
        List.getD_cons_zero, List.getD_cons_succ, pack32, BitVec.extractLsb'_zero]
      rw [memRegion_split_sub ($m).sp 4096 3936 160]
      rw [memRegion_split_sub ($m).sp 160 16 144]
      rw [memRegion_split_sub ($m).sp 144 7 137]
      rw [memRegion_split_sub ($m).sp 137 25 112]
      rw [memRegion_split_sub ($m).sp 112 8 104]
      rw [memRegion_split_sub ($m).sp 104 8 96]
      rw [memRegion_split_sub ($m).sp 96 1 95]
      rw [memRegion_split_sub ($m).sp 95 15 80]
      rw [memRegion_split_sub ($m).sp 80 1 79]
      rw [memRegion_split_sub ($m).sp 79 7 72]
      rw [memRegion_split_sub ($m).sp 72 8 64]
      rw [memRegion_split_sub ($m).sp 64 32 32]
      rw [memRegion_split_sub ($m).sp 32 8 24]
      rw [memRegion_split_sub ($m).sp 24 8 16]
      rw [memRegion_split_sub ($m).sp 16 8 8]
      wp_done))

theorem exactArray32_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC12.rebase rlpPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_exact_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeExactArray32 [] initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 ([] : List UInt8).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeExactArray32 []))).length by assumption).trans
      (arrayRecord_exact32_length _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 48 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons,
    List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  have fallback : ArrayFallback 32 [] := trivial
  wp_cut_codeLoaded
  wp_steps
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_steps
  exactArray32_fallback_finish a s0 [] using fallback

theorem exactArray32_fallback_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (fallback : ArrayFallback 32 (first :: tail)) :
    let prog := rlpPC12.rebase rlpPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_exact_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeExactArray32 (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 ((first :: tail) : List UInt8).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeExactArray32 (first :: tail)))).length by assumption).trans
      (arrayRecord_exact32_length _)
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
  by_cases hfit : 33 ≤ (first :: tail).length
  · have hguard : ConditionHolds .HI
        (addsPState64 (BitVec.ofNat 64 (first :: tail).length - 33#64) 33#64) = false := by
      rw [conditionHolds_hi_addsPState64]; bv_arith
    have hneq : first.toNat ≠ 160 := by
      change first.toNat ≠ 160 ∨ tail.length < 32 at fallback
      have hl : (first :: tail).length = tail.length + 1 := rfl
      omega
    have hneqBV : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec) ≠ 160#32 := by bv_arith
    wp_steps
    exactArray32_fallback_finish a s0 (first :: tail) using fallback
  · have hguard : ConditionHolds .HI
        (addsPState64 (BitVec.ofNat 64 (first :: tail).length - 33#64) 33#64) = true := by
      rw [conditionHolds_hi_addsPState64]; bv_arith
    wp_steps
    exactArray32_fallback_finish a s0 (first :: tail) using fallback

end CaseStudies.AlloyRlp.Proofs
