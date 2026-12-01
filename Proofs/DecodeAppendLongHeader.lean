module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendLongWidth (first : UInt8) : Nat :=
  first.toNat - (if 248 ≤ first.toNat then 247 else 183)

theorem appendLongWidth_bounds (first : UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat) :
    1 ≤ appendLongWidth first ∧ appendLongWidth first ≤ 8 := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  unfold appendLongWidth
  split <;> omega

set_option hygiene false in
macro "append_long_facts" : tactic =>
  `(tactic| (
    have hu : first.toNat < 256 := first.toBitVec.isLt
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
    have hb : (first :: rest).length < 2^64 := by
      simp only [List.length_cons] at *; omega
    have hnz : BitVec.ofNat 64 (first :: rest).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hcmp64 : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
    have hlistActual : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hw := appendLongWidth_bounds first hp
    have hwidth : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) -
          (if (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 247#32 = false
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 (appendLongWidth first) := by
      unfold appendLongWidth; split <;> bv_bits
    have hwidthActual : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 =
        BitVec.ofNat 64 (appendLongWidth first) := by
      unfold appendLongWidth; split <;> bv_bits))

/-- All sixteen long prefixes reject a truncated length field before reading
any byte of that field. The vector remains entirely in the frame. -/
theorem appendCore_long_truncated [RlpTierCHeapPlaced] (first : UInt8) (rest : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : rest.length < appendLongWidth first) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: rest) 2) := by
  dsimp only
  wp_entry
  append_long_facts
  have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (appendLongWidth first)) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

/-- With a complete long length field, a zero first digit is rejected for
every width, even when later length digits are nonzero. -/
theorem appendCore_long_zero [RlpTierCHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : appendLongWidth first ≤ tail.length + 1) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: 0 :: tail) 1) := by
  dsimp only
  wp_entry
  let rest : List UInt8 := 0 :: tail
  append_long_facts
  have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (appendLongWidth first)) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

/-- One-byte long lengths below 56 are noncanonical for both string and list
prefixes. Zero was handled separately as a leading-zero error. -/
theorem appendCore_long_one_small [RlpTierCHeapPlaced] (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: second :: tail) 4) := by
  dsimp only
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  let rest : List UInt8 := second :: tail
  append_long_facts
  have hwidthNat : appendLongWidth first = 1 := by
    unfold appendLongWidth; split <;> omega
  have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (appendLongWidth first)) = false := by
    simp only [hwidthNat, rest, List.length_cons] at *; bv_arith
  simp only [hwidthNat] at hcompare
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ult 56#64 = true := by bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

/-- A complete one-byte length field checks the full declared payload extent
before rejecting a string/list mismatch. This also covers arbitrary suffixes. -/
theorem appendCore_long_one_payload [RlpTierCHeapPlaced] (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat)
    (he : first.toNat = 184 ∨ tail.length < second.toNat) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: second :: tail)
        (if second.toNat ≤ tail.length then 6 else 2)) := by
  dsimp only
  by_cases hf : second.toNat ≤ tail.length
  all_goals
    simp only [hf, ↓reduceIte]
    wp_entry
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    let rest : List UInt8 := second :: tail
    append_long_facts
    have hwidthNat : appendLongWidth first = 1 := by
      unfold appendLongWidth; split <;> omega
    have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult 1#64 = false := by
      simp only [rest, List.length_cons] at *; bv_arith
    have hsecond : second.toBitVec.toNat = second.toNat := rfl
    have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
    have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ult 56#64 = false := by bv_arith
    have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
        (BitVec.ofNat 64 (first :: rest).length - 2#64) = decide (second.toNat ≤ tail.length) := by
      simp only [hf, decide_true, decide_false]
      simp only [rest, List.length_cons] at *
      bv_arith
    simp only [hf, decide_true, decide_false] at hbody
    have hisList : (if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
        1#32 else 0#32).getLsbD 0 = decide (first.toNat = 248) := by
      by_cases hl : first.toNat = 248
      all_goals simp only [hl, decide_true, decide_false]; bv_bits
    have hnotList : second.toNat ≤ tail.length → first.toNat = 184 := by intro _; omega
    try have hstring : first.toNat = 184 := by omega
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    append_header_memory
    wp_steps
    repeat' (wp_step; wp_steps)
    append_header_finish

/-- Every nonempty short-list prefix rejects a payload shorter than declared,
without inspecting or changing the existing vector. -/
theorem appendCore_shortList_truncated [RlpTierCHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : 193 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: tail) 2) := by
  dsimp only
  wp_entry
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hb : (first :: tail).length < 2^64 := by simp only [List.length_cons] at *; omega
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hshort : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&& 255#64 =
      BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hfit : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (first.toNat - 192)) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  append_header_finish

end CaseStudies.AlloyRlp.Proofs
