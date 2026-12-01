module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly
import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstError
import CaseStudies.AlloyRlp.Proofs.HeapVecU8Items

namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib Proofs

-- These are restricted contracts, not checks of DecodeVecU8Correct.
example (h : HeapContext) (bytes initial : List UInt8)
    (hn : HeapVecU8HeaderOnly bytes) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapCallSpec mpl h (decoderArgs bytes) bytes initial 1
        (decodeVecU8Result bytes)) :=
  heapVecU8_headerOnly h bytes initial hn

example [RlpHeapPlaced] (h : HeapContext) (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : first.toNat < 248 ∨
      tail.length < heapLongWidth first + bigEndian (tail.take (heapLongWidth first)) ∨
      (tail.take (heapLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (heapLongWidth first)) ≤ 55) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeVecU8Result (first :: tail)))) :=
  heapVecU8_long_noalloc h first tail initial hp he

example [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (rest suffix initial : List UInt8) (hp : first.toNat = 193 + rest.length)
    (hr : rest.length < 55) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: (rest ++ suffix)))
          (first :: 0 :: (rest ++ suffix)) initial 1
          (decodeVecU8Result (first :: 0 :: (rest ++ suffix))))) :=
  heapVecU8_shortList_zero h first rest suffix initial hp hr

example [RlpHeapPlaced] (h : HeapContext) (first second : UInt8)
    (rest suffix initial : List UInt8) (hp : first.toNat = 194 + rest.length)
    (hr : rest.length < 54) (hs : second.toNat < 128) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 129 :: second :: (rest ++ suffix)))
          (first :: 129 :: second :: (rest ++ suffix)) initial 1
          (decodeVecU8Result (first :: 129 :: second :: (rest ++ suffix))))) :=
  heapVecU8_shortList_besu h first second rest suffix initial hp hr hs

example (width : Nat) (bytes : List UInt8) (a b : Nat)
    (ha : bytes.length ≤ a) (hb : bytes.length ≤ b) :
    decodeUIntItems width a bytes = decodeUIntItems width b bytes :=
  heap_items_fuel width bytes a b ha hb

example (width fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems width fuel bytes = .ok values) :
    values.length ≤ bytes.length ∧ ∀ value ∈ values, value < 256 ^ width :=
  heap_items_length width fuel bytes values ho

-- Exact width boundaries and both long-form prefix families.
example : decodeVecU8Result [185, 1, 0] = { error := 1 } := by decide
example : decodeVecU8Result [249, 1, 0] = { error := 1 } := by decide
example : decodeVecU8Result [186, 1, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [250, 1, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [187, 1, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [251, 1, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [188, 1, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [252, 1, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [189, 1, 0, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [253, 1, 0, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [190, 1, 0, 0, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [254, 1, 0, 0, 0, 0, 0, 0] = { error := 1 } := by decide
example : decodeVecU8Result [191, 255, 255, 255, 255, 255, 255, 255, 255] =
    { error := 1 } := by decide
example : decodeVecU8Result [255, 255, 255, 255, 255, 255, 255, 255, 255] =
    { error := 1 } := by decide
example : decodeVecU8Result ([185, 1, 0] ++ List.replicate 256 0 ++ [255]) =
    { error := 8 } := by decide
-- Full payload presence does not excuse a noncanonical first child.
example : decodeVecU8Result ([247, 0] ++ List.replicate 54 1 ++ [128]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([247, 129, 127] ++ List.replicate 53 1 ++ [128]) =
    { error := 2 } := by decide
example : decodeVecU8Result [194, 129, 0, 255] = { error := 2 } := by decide

end CaseStudies.AlloyRlp
