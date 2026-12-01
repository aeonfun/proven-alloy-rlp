module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesLongErrors
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapBytes_long_field_model (first : UInt8) (field tail : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian field) :
    decodeBytesResult (first :: (field ++ tail)) =
      { error := if bigEndian field ≤ tail.length then 9 else 1 } := by
  have hwidth : heapLongWidth first = field.length := by
    unfold heapLongWidth
    split <;> omega
  have hn : ¬first.toNat < 128 := by omega
  have hs : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hbound := bigEndian_fits field hw.2
  have hsize : ¬bigEndian field ≤ 55 := by omega
  have hlength : ¬field.length < field.length := by omega
  have hfull : (1 + field.length + bigEndian field ≤ field.length + tail.length + 1) ↔
      bigEndian field ≤ tail.length := by omega
  have hnotbig : ¬18446744073709551616 ≤ bigEndian field := by omega
  have hwidth' : first.toNat - (if 248 ≤ first.toNat then 247 else 183) =
      field.length := hwidth
  have hh : decodeHeader (first :: (field ++ tail)) =
      if bigEndian field ≤ tail.length then
        .ok (⟨decide (248 ≤ first.toNat), bigEndian field⟩, 1 + field.length)
      else .error .inputTooShort := by
    simp only [decodeHeader, hn, hs, hl, ↓reduceIte, hwidth', List.take_left,
      hlength, hz, hnotbig, hsize, explicitHeader,
      List.length_cons, List.length_append, hfull]
  by_cases hf : bigEndian field ≤ tail.length
  · have hstring : 248 ≤ first.toNat := by omega
    simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
      decodeBytes, hh, hf, hstring,
      Except.mapError, Except.bind, Bind.bind, heapByteResult,
      DecodeError.code]
  · simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
      decodeBytes, hh, hf,
      Except.mapError, Except.bind, Bind.bind, heapByteResult,
      DecodeError.code, RlpError.code]

theorem heapBytes_long_two [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 185 ∨ first.toNat = 249) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: d0 :: d1 :: tail))
          (first :: d0 :: d1 :: tail) initial 1
          (decodeBytesResult (first :: d0 :: d1 :: tail)))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1] := by simp only [bigEndian, List.foldl_cons,
    List.foldl_nil, Nat.mul_zero, Nat.zero_add]; omega
  have hm := heapBytes_long_field_model first [d0, d1] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he
  change decodeBytesResult (first :: d0 :: d1 :: tail) = _ at hm
  rw [hm]
  by_cases hf : bigEndian [d0, d1] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    wp_entry
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    have hwidthNat : heapLongWidth first = 2 := by
      rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
    let rest : List UInt8 := d0 :: d1 :: tail
    have hrestlen : rest.length = tail.length + 2 := by simp [rest]
    heap_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = 2#64 := by bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits [d0, d1] (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64 - 2#64) = true := by
      simp only [rest, List.length_cons] at *; bv_arith
    have hstring : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 247#32 = false := by
      bv_arith
    heap_bytes_error_start (first :: rest), 9
    simp only [rest, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [pair_length, ← show bigEndian [d0, d1] = 256 * d0.toNat + d1.toNat by
      simp [bigEndian]]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 9
  · simp only [hf, ↓reduceIte]
    wp_entry
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    have hwidthNat : heapLongWidth first = 2 := by
      rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
    let rest : List UInt8 := d0 :: d1 :: tail
    have hrestlen : rest.length = tail.length + 2 := by simp [rest]
    heap_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = 2#64 := by bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits [d0, d1] (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64 - 2#64) = false := by
      simp only [rest, List.length_cons] at *; bv_arith
    heap_bytes_error_start (first :: rest), 1
    simp only [rest, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [pair_length, ← show bigEndian [d0, d1] = 256 * d0.toNat + d1.toNat by
      simp [bigEndian]]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 1

set_option hygiene false in
macro "heap_bytes_long_fields_error " first:ident "," field:term "," tail:ident "," width:term "," code:term : tactic =>
  `(tactic| (
    wp_entry
    have hp : (184 ≤ ($first).toNat ∧ ($first).toNat ≤ 191) ∨ 248 ≤ ($first).toNat := by omega
    have hwidthNat : heapLongWidth $first = $width := by
      rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
    let rest : List UInt8 := $field ++ $tail
    have hrestlen : rest.length = ($tail).length + $width := by simp [rest]
    heap_long_entry $first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth $first)).ule
        (BitVec.ofNat 64 ($first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits $field (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 ($first :: rest).length - BitVec.ofNat 64 (1 + $width)) =
          decide (bigEndian $field ≤ ($tail).length) := by
      simp only [hf, decide_true, decide_false]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring : (BitVec.zeroExtend 64 ($first).toBitVec).ult 248#64 =
        decide (($first).toNat < 248) := by
      by_cases hsflag : ($first).toNat < 248 <;>
        simp only [hsflag, decide_true, decide_false] <;> bv_arith
    heap_bytes_error_start ($first :: rest), $code
    simp only [rest, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hf hsmall hbody
    simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish $code))
theorem heapBytes_long_three [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 186 ∨ first.toNat = 250) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2] ++ tail)))
          (first :: ([d0, d1, d2] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2], tail, 3, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2], tail, 3, 1

theorem heapBytes_long_four [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 187 ∨ first.toNat = 251) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2, d3]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2, d3] ++ tail)))
          (first :: ([d0, d1, d2, d3] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2, d3] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2, d3] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2, d3], tail, 4, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2, d3], tail, 4, 1


theorem heapBytes_long_five [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 d4 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 188 ∨ first.toNat = 252) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2, d3, d4]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2, d3, d4] ++ tail)))
          (first :: ([d0, d1, d2, d3, d4] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2, d3, d4] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2, d3, d4] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3, d4] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4], tail, 5, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4], tail, 5, 1


theorem heapBytes_long_six [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 d4 d5 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 189 ∨ first.toNat = 253) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)))
          (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2, d3, d4, d5] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2, d3, d4, d5] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3, d4, d5] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5], tail, 6, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5], tail, 6, 1


theorem heapBytes_long_seven [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 d4 d5 d6 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 190 ∨ first.toNat = 254) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)))
          (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2, d3, d4, d5, d6] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3, d4, d5, d6] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6], tail, 7, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6], tail, 7, 1


theorem heapBytes_long_eight [RlpHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)))
          (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) initial 1
          (decodeBytesResult (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [heapBytes_long_field_model first [d0, d1, d2, d3, d4, d5, d6, d7] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : 248 ≤ first.toNat := by omega
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 9
  · simp only [hf, ↓reduceIte]
    heap_bytes_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 1


theorem heapBytes_long_field [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (field tail initial : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0)
    (he : 248 ≤ first.toNat ∨ tail.length < bigEndian field) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: (field ++ tail)))
          (first :: (field ++ tail)) initial 1
          (decodeBytesResult (first :: (field ++ tail))))) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      simp at hw
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact heapBytes_long_two h first d0 d1 tail initial
          (by simpa using hp) (by simpa using hz) he
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact heapBytes_long_three h first d0 d1 d2 tail initial
            (by simpa using hp) (by simpa using hz) he
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact heapBytes_long_four h first d0 d1 d2 d3 tail initial
              (by simpa using hp) (by simpa using hz) he
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact heapBytes_long_five h first d0 d1 d2 d3 d4 tail initial
                (by simpa using hp) (by simpa using hz) he
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact heapBytes_long_six h first d0 d1 d2 d3 d4 d5 tail initial
                  (by simpa using hp) (by simpa using hz) he
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact heapBytes_long_seven h first d0 d1 d2 d3 d4 d5 d6 tail initial
                    (by simpa using hp) (by simpa using hz) he
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact heapBytes_long_eight h first d0 d1 d2 d3 d4 d5 d6 d7 tail initial
                      (by simpa using hp) (by simpa using hz) he
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega

/-- Every long-form list, and every malformed or truncated long-form string,
returns before the first allocation. No restriction on the length-field width,
input suffix, output initialization or allocator state is introduced. -/
theorem heapBytes_long_noalloc [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : 248 ≤ first.toNat ∨
      tail.length < heapLongWidth first + bigEndian (tail.take (heapLongWidth first)) ∨
      (tail.take (heapLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (heapLongWidth first)) ≤ 55) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeBytesResult (first :: tail)))) := by
  by_cases ht : tail.length < heapLongWidth first
  · exact heapBytes_long_truncated h first tail initial hp ht
  · have hfield : heapLongWidth first ≤ tail.length := by omega
    have hw := heapLongWidth_bounds first hp
    cases tail with
    | nil => simp at hfield; omega
    | cons d0 rest =>
      by_cases hz : d0 = 0
      · subst d0
        exact heapBytes_long_zero h first rest initial hp (by simpa using hfield)
      · by_cases hw1 : heapLongWidth first = 1
        · have hprefix : first.toNat = 184 ∨ first.toNat = 248 := by
            unfold heapLongWidth at hw1
            split at hw1 <;> omega
          have hd0 : 0 < d0.toNat := by
            have hn : d0.toNat ≠ 0 := by
              intro heq
              apply hz
              apply UInt8.eq_iff_toBitVec_eq.mpr
              exact BitVec.eq_of_toNat_eq heq
            omega
          by_cases hs : d0.toNat < 56
          · exact heapBytes_long_small h first d0 rest initial hprefix ⟨hd0, hs⟩
          · by_cases hf : rest.length < d0.toNat
            · exact heapBytes_long_one_truncated h first d0 rest initial hprefix (by omega) hf
            · have hstring : 248 ≤ first.toNat := by
                simp only [hw1, List.take_succ_cons, List.take_zero, bigEndian,
                  List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
                  List.head?_cons, Option.some.injEq, hz, false_or,
                  List.length_cons] at he
                omega
              exact heapBytes_long_one_list h first d0 rest initial
                (by omega) (by omega) (by omega)
        · let field := (d0 :: rest).take (heapLongWidth first)
          let suffix := (d0 :: rest).drop (heapLongWidth first)
          have hlen : field.length = heapLongWidth first := by
            simp only [field, List.length_take, Nat.min_eq_left hfield]
          have hsplit : field ++ suffix = d0 :: rest := List.take_append_drop _ _
          have hlength : (d0 :: rest).length = heapLongWidth first + suffix.length := by
            have ht := congrArg List.length hsplit
            simpa only [List.length_append, hlen] using ht.symm
          have hwidth : 2 ≤ field.length ∧ field.length ≤ 8 := by omega
          have hprefix : first.toNat = 183 + field.length ∨
              first.toNat = 247 + field.length := by
            rw [hlen]
            unfold heapLongWidth
            split <;> omega
          have hhead : field.head? ≠ some 0 := by
            dsimp only [field]
            rw [List.take_cons (by omega)]
            simpa using hz
          have herr : 248 ≤ first.toNat ∨ suffix.length < bigEndian field := by
            have hlarge := heap_be_long_large field hwidth.1 hhead
            change 248 ≤ first.toNat ∨
              (d0 :: rest).length < heapLongWidth first + bigEndian field ∨
              field.head? = some 0 ∨ bigEndian field ≤ 55 at he
            simp only [hhead, false_or] at he
            omega
          simpa only [hsplit] using heapBytes_long_field h first field suffix initial
            hwidth hprefix hhead herr


end CaseStudies.AlloyRlp.Proofs
