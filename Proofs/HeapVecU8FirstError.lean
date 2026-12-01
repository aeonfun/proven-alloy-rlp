module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapVecU8_shortList_zero_model (first : UInt8) (rest suffix : List UInt8)
    (hp : first.toNat = 193 + rest.length) (hb : rest.length < 55) :
    decodeVecU8Result (first :: 0 :: (rest ++ suffix)) = { error := 3 } := by
  have hfit : 1 + (first.toNat - 192) ≤ (first :: 0 :: (rest ++ suffix)).length := by
    simp only [List.length_cons, List.length_append]; omega
  have hsize : first.toNat - 192 = 1 + rest.length := by omega
  have hfit' : 1 + (1 + rest.length) ≤ rest.length + suffix.length + 1 + 1 := by omega
  have htake : List.take (1 + rest.length) (0 :: (rest ++ suffix)) = 0 :: rest := by
    rw [Nat.add_comm 1, List.take_succ_cons, List.take_left]
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega,
    show 192 ≤ first.toNat ∧ first.toNat ≤ 247 by omega,
    explicitHeader, hfit', hsize, htake, decodeUIntItems, decodeUInt,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult,
    DecodeError.code, RlpError.code]

theorem heapVecU8_shortList_zero [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (rest suffix initial : List UInt8)
    (hprefix : first.toNat = 193 + rest.length) (hrest : rest.length < 55) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: (rest ++ suffix)))
          (first :: 0 :: (rest ++ suffix)) initial 1
          (decodeVecU8Result (first :: 0 :: (rest ++ suffix))))) := by
  dsimp only
  rw [heapVecU8_shortList_zero_model first rest suffix hprefix hrest]
  wp_entry
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hb : (first :: 0 :: (rest ++ suffix)).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: 0 :: (rest ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 (rest.length + 1) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (rest.length + 1)).ule
      (BitVec.ofNat 64 (first :: 0 :: (rest ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.truncate 32 (BitVec.ofNat 64 (rest.length + 1)) ≠ 0#32 := by bv_arith
  heap_error_start (first :: 0 :: (rest ++ suffix)), 3
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 3

theorem heapVecU8_shortList_besu_model (first second : UInt8) (rest suffix : List UInt8)
    (hp : first.toNat = 194 + rest.length) (hb : rest.length < 54)
    (hs : second.toNat < 128) :
    decodeVecU8Result (first :: 129 :: second :: (rest ++ suffix)) = { error := 2 } := by
  have hsize : first.toNat - 192 = 2 + rest.length := by omega
  have hfit : 1 + (2 + rest.length) ≤ rest.length + suffix.length + 1 + 1 + 1 := by omega
  have htake : List.take (2 + rest.length) (129 :: second :: (rest ++ suffix)) =
      129 :: second :: rest := by
    rw [show 2 + rest.length = (rest.length + 1) + 1 by omega,
      List.take_succ_cons, List.take_succ_cons, List.take_left]
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega,
    show 192 ≤ first.toNat ∧ first.toNat ≤ 247 by omega,
    explicitHeader, hfit, hsize, htake, decodeUIntItems, decodeUInt, hs,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult,
    DecodeError.code, RlpError.code]

/-- A noncanonical first child is rejected before any allocation, for every
short-list length and arbitrary bytes both inside and outside that list. -/
theorem heapVecU8_shortList_besu [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (rest suffix initial : List UInt8)
    (hprefix : first.toNat = 194 + rest.length) (hrest : rest.length < 54)
    (hs : second.toNat < 128) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 129 :: second :: (rest ++ suffix)))
          (first :: 129 :: second :: (rest ++ suffix)) initial 1
          (decodeVecU8Result (first :: 129 :: second :: (rest ++ suffix))))) := by
  dsimp only
  rw [heapVecU8_shortList_besu_model first second rest suffix hprefix hrest hs]
  wp_entry
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hb : (first :: 129 :: second :: (rest ++ suffix)).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: 129 :: second :: (rest ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 (rest.length + 2) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (rest.length + 2)).ule
      (BitVec.ofNat 64 (first :: 129 :: second :: (rest ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.truncate 32 (BitVec.ofNat 64 (rest.length + 2)) ≠ 0#32 := by bv_arith
  have hneone : BitVec.ofNat 64 (rest.length + 2) ≠ 1#64 := by bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  heap_error_start (first :: 129 :: second :: (rest ++ suffix)), 2
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 2

end CaseStudies.AlloyRlp.Proofs
