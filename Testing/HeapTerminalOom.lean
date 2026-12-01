module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/-- The only newly permitted abnormal outcome is allocator OOM. -/
example (mpl : MultiPlacement) (h : HeapContext) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s0 sf : State) :
    (heapCallSpec mpl h (decoderArgs bytes) bytes initial width result).onPanic m s0 sf =
      ⌜False⌝ := rfl

example (mpl : MultiPlacement) (h : HeapContext) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (code : BitVec 64)
    (s0 sf : State) :
    (heapCallSpec mpl h (decoderArgs bytes) bytes initial width result).onExit m code s0 sf =
      ⌜False⌝ := rfl

/-- In particular, the OOM outcome for one returned vector is not conditioned
on successful pure decoding or its particular payload/error record. -/
example (mpl : MultiPlacement) (h : HeapContext) (bytes initial : List UInt8)
    (width : Nat) (result result' : HeapResult) :
    (heapCallSpec mpl h (decoderArgs bytes) bytes initial width result).onOom =
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width result').onOom := rfl

/-- Pin the effective request that makes a capacity-only OOM exclusion invalid. -/
example : MallocngStepBound (16 + MaxAlignedAllocAlign) 1 = 2181054464 := by decide
example : MallocngStepBound (16 + MaxAlignedAllocAlign) 1 > 113303552 := by decide

end CaseStudies.AlloyRlp.Testing
