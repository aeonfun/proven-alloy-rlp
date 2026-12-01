module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstContract

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs

example : decodeVecU8Result ([248, 56, 0] ++ List.replicate 55 1) =
    { error := 3 } := by decide
example : decodeVecU8Result ([248, 56, 129, 127] ++ List.replicate 54 1) =
    { error := 2 } := by decide
example : decodeVecU8Result ([248, 56, 130, 1, 0] ++ List.replicate 53 1) =
    { error := 6 } := by decide
example : decodeVecU8Result ([248, 56, 130, 0, 1] ++ List.replicate 53 1) =
    { error := 6 } := by decide
example : decodeVecU8Result ([248, 56, 184, 0] ++ List.replicate 54 1) =
    { error := 3 } := by decide
example : decodeVecU8Result ([248, 56, 184, 55] ++ List.replicate 54 1) =
    { error := 4 } := by decide
example : decodeVecU8Result ([248, 56, 185, 1, 0] ++ List.replicate 53 1) =
    { error := 1 } := by decide
example : decodeVecU8Result ([248, 56, 192] ++ List.replicate 55 1) =
    { error := 9 } := by decide
example : decodeVecU8Result ([248, 56, 247] ++ List.replicate 55 1) =
    { error := 9 } := by decide
example : decodeVecU8Result ([248, 56, 184, 56] ++ List.replicate 54 1 ++ [255, 255]) =
    { error := 1 } := by decide
example : decodeVecU8Result ([248, 56, 191] ++ List.replicate 55 0 ++ [255]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([249, 1, 0, 0] ++ List.replicate 255 1 ++ [255]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([249, 1, 0, 129, 1] ++ List.replicate 254 1 ++ [128]) =
    { error := 2 } := by decide
set_option maxRecDepth 1000000 in
example : decodeVecU8Result ([250, 1, 0, 0, 130, 128, 0] ++ List.replicate 65533 1) =
    { error := 6 } := by decide

/-- A byte beyond the declared list cannot complete a first child. -/
example (suffix : List UInt8) :
    decodeVecU8Result ([248, 56, 184, 56] ++ List.replicate 54 1 ++ suffix) =
      { error := 1 } := by
  apply heapVecU8_first_error_model
    _ { list := true, payloadLength := 56 } 2 184 (56 :: List.replicate 54 1)
    (.header .inputTooShort)
  · simp [decodeHeader, bigEndian, explicitHeader]
  · rfl
  · simp
  · decide

/-- No new wire-shape or allocation premise: the actual entry point is proved
from the reviewed header/payload/scalar functions for arbitrary inputs. -/
example [RlpHeapPlaced] (h : HeapContext) (bytes initial : List UInt8)
    (header : Header) (off : Nat) (child : UInt8) (tail : List UInt8) (e : DecodeError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = child :: tail)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (Arm64.Obj.MultiPlacedLib.withCodeLoaded alloyRlpHeapMultiLib heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) :=
  heapVecU8_first_error h bytes initial header off child tail e ho hl hp he

end CaseStudies.AlloyRlp
