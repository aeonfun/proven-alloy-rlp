module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8ShortFirst

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs

example : decodeVecU8Result [193, 129, 255] = { error := 1 } := by decide
example : decodeVecU8Result [194, 130, 128, 255] = { error := 1 } := by decide
example : decodeVecU8Result [195, 130, 128, 0, 255] = { error := 6 } := by decide
example : decodeVecU8Result [194, 184, 0, 255] = { error := 3 } := by decide
example : decodeVecU8Result [194, 184, 1, 255] = { error := 4 } := by decide
example : decodeVecU8Result [193, 192, 255] = { error := 9 } := by decide
example : decodeVecU8Result [193, 0, 255] = { error := 3 } := by decide
example : decodeVecU8Result [194, 129, 0, 255] = { error := 2 } := by decide

/-- The real entry point, full reviewed heap contract, arbitrary initial record,
allocator interface, input suffix, scalar error and legal machine placement. -/
example [RlpHeapPlaced] (h : HeapContext)
    (first child : UInt8) (tail suffix initial : List UInt8) (e : DecodeError)
    (hp : first.toNat = 193 + tail.length) (hs : tail.length < 55)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (Arm64.Obj.MultiPlacedLib.withCodeLoaded alloyRlpHeapMultiLib heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ((child :: tail) ++ suffix)))
          (first :: ((child :: tail) ++ suffix)) initial 1
          (decodeVecU8Result (first :: ((child :: tail) ++ suffix))))) :=
  heapVecU8_shortList_first_error h first child tail suffix initial e hp hs he

end CaseStudies.AlloyRlp
