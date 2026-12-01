module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

structure AppendCoreMemory where
  input : BitVec 64
  cursor : BitVec 64
  output : BitVec 64
  sp : BitVec 64

/-- The allocation-free header ABI. The vector record and its entire
allocation belong in the separating frame and are never inspected or changed.
The tag is Rust's internal discriminant, before the wrapper's translation. -/
def appendCoreHeaderSpec (bytes : List UInt8) (tag : Nat) : Spec AppendCoreMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.output ∧ s.readReg64 .x1 = m.cursor ∧
      s.sp = m.sp ∧ 112 ≤ m.sp.toNat ∧ bytes.length < 2^64⌝ ∗
    inputBytes m.input bytes ∗ (m.cursor ↦₆₄ m.input) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion m.output 24 ∗ memRegion (m.sp - 112#64) 112
  post := fun m s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    inputBytes m.input bytes ∗ memRegion m.cursor 16 ∗
    (m.output ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (m.output + 8#64) 16 ∗
    memRegion (m.sp - 112#64) 112

set_option hygiene false in
macro "append_header_memory" : tactic =>
  `(tactic| (
    wp_conv_pre => rw [memRegion_split a.output 8 16 (by decide), memRegion_eight]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim; intro oldTag))

set_option hygiene false in
macro "append_header_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split_sub a.sp 112 48 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.cursor 8 8 (by decide)]
    unfold MallocngProcPreserved
    wp_done))

theorem appendCore_empty [RlpTierCHeapPlaced] :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec [] 2) := by
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

theorem appendCore_literal [RlpTierCHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : first.toNat < 128) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: tail) 6) := by
  dsimp only
  wp_entry
  have hlenpos : 0 < (first :: tail).length := by simp
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

set_option hygiene false in
macro "append_short_string_facts" : tactic =>
  `(tactic| (
    have hu : first.toNat < 256 := first.toBitVec.isLt
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
    have hlenpos : 0 < (first :: tail).length := by simp
    have hbound : (first :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_bits
    have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 =
        BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
    have hsizeDirect : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
        BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
    have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith))

theorem appendCore_shortString [RlpTierCHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: tail)
        (if first.toNat - 128 ≤ tail.length then 6 else 2)) := by
  dsimp only
  by_cases hfit : first.toNat - 128 ≤ tail.length
  all_goals
    simp only [hfit, ↓reduceIte]
    wp_entry
    append_short_string_facts
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = decide (first.toNat - 128 ≤ tail.length) := by
      simp only [hfit, decide_true, decide_false]
      simp only [List.length_cons] at *
      bv_arith
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    append_header_memory
    wp_steps
    repeat' (wp_step; wp_steps)
    append_header_finish

theorem appendCore_81_empty [RlpTierCHeapPlaced] :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec [129] 2) := by
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, List.map_nil,
    pointsToBytesRO_nil, sepConj_emp]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

theorem appendCore_81 [RlpTierCHeapPlaced] (second : UInt8) (tail : List UInt8) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (129 :: second :: tail)
        (if second.toNat < 128 then 3 else 6)) := by
  dsimp only
  by_cases hp : second.toNat < 128
  all_goals
    simp only [hp, ↓reduceIte]
    wp_entry
    have hu : second.toBitVec.toNat = second.toNat := rfl
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = decide (¬second.toNat < 128) := by
      simp only [hp, not_true_eq_false, not_false_eq_true, decide_true, decide_false]
      have hb := second.toBitVec.isLt
      bv_bits
    simp only [hp, not_true_eq_false, not_false_eq_true, decide_true, decide_false] at hsign
    have hlenpos : 0 < (129 :: second :: tail : List UInt8).length := by simp
    have hbound : (129 :: second :: tail : List UInt8).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length ≠ 0#64 := by bv_arith
    have hrem : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    append_header_memory
    wp_steps
    repeat' (wp_step; wp_steps)
    append_header_finish

theorem appendCore_emptyList [RlpTierCHeapPlaced] (tail : List UInt8) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (192 :: tail) (2^64 - 1)) := by
  dsimp only
  wp_entry
  have hlenpos : 0 < (192 :: tail : List UInt8).length := by simp
  have hbound : (192 :: tail : List UInt8).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail : List UInt8).length ≠ 0#64 := by bv_arith
  have hremaining : (0#64).ule (BitVec.ofNat 64 (192 :: tail : List UInt8).length - 1#64) = true := by bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

end CaseStudies.AlloyRlp.Proofs
