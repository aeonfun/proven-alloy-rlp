module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapVecU64_long_small_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    decodeVecU64Result (first :: second :: tail) = { error := 4 } := by
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hle : second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  rcases hp with hp | hp <;>
    simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, hp, hne, hle, hlt, bigEndian,
      Except.mapError, Except.bind, Bind.bind, Except.map, heapWordResult,
      DecodeError.code, RlpError.code]

theorem heapVecU64_long_small [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 8 (decodeVecU64Result (first :: second :: tail)))) := by
  dsimp only
  rw [heapVecU64_long_small_model first second tail hprefix hs]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heap64LongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heap64LongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap64_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = true := by bv_arith
  heap64_error_start (first :: rest), 4
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 4

theorem heapVecU64_long_one_truncated_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    decodeVecU64Result (first :: second :: tail) = { error := 1 } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : ¬2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  rcases hp with hp | hp <;>
    simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
      Except.mapError, Except.bind, Bind.bind, Except.map, heapWordResult,
      DecodeError.code, RlpError.code]

theorem heapVecU64_long_one_truncated [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 8 (decodeVecU64Result (first :: second :: tail)))) := by
  dsimp only
  rw [heapVecU64_long_one_truncated_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heap64LongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heap64LongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap64_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  heap64_error_start (first :: rest), 1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 1

theorem heapVecU64_long_one_string_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    decodeVecU64Result (first :: second :: tail) = { error := 8 } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : 2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapWordResult, DecodeError.code]

theorem heapVecU64_long_one_string [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 8 (decodeVecU64Result (first :: second :: tail)))) := by
  dsimp only
  rw [heapVecU64_long_one_string_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heap64LongWidth first = 1 := by simp [heap64LongWidth, hprefix]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap64_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = true := by
    simp only [rest, List.length_cons] at *; bv_arith
  heap64_error_start (first :: rest), 8
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 8

end CaseStudies.AlloyRlp.Proofs
