module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Long

namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib Proofs

-- Restricted machine-code contracts only. The unrestricted Tier B target is
-- deliberately not claimed until allocation, growth and cleanup are proved.
example [RlpHeapPlaced] (h : HeapContext) (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (192 :: tail)) (192 :: tail) initial 1
          (decodeVecU8Result (192 :: tail)))) :=
  heapVecU8_emptyList h tail initial

example [RlpHeapPlaced] (h : HeapContext) (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (193 :: 129 :: tail)) (193 :: 129 :: tail) initial 1
          (decodeVecU8Result (193 :: 129 :: tail)))) :=
  heapVecU8_childBoundary h tail initial

example [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: tail))
          (first :: 0 :: tail) initial 1 (decodeVecU8Result (first :: 0 :: tail)))) :=
  heapVecU8_long_zero h first tail initial hp hf

example [RlpHeapPlaced] (h : HeapContext) (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (248 :: 55 :: tail))
          (248 :: 55 :: tail) initial 1 (decodeVecU8Result (248 :: 55 :: tail)))) :=
  heapVecU8_long_small h 248 55 tail initial (by decide) (by decide)

-- The child cannot borrow the final byte from beyond the outer list boundary.
example : decodeVecU8Result [193, 129, 128] = { error := 1 } := by decide
-- Canonicality is checked before looking for a long-form payload.
example : decodeVecU8Result [248, 55] = { error := 4 } := by decide
example : decodeVecU8Result [184, 55] = { error := 4 } := by decide
example : decodeVecU8Result [248, 56] = { error := 1 } := by decide

end CaseStudies.AlloyRlp
