module

public import CaseStudies.AlloyRlp.Spec.HeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64

/-- Tier B normal-return contract with the same resource precondition,
result, ownership and budget postcondition. The terminal OOM alternative is
excluded by the concrete allocator execution proof. -/
def heapNoOomCallSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) : Spec CallMemory :=
  { heapCallSpec mpl h args bytes initial width result with onOom := fun _ _ _ => ⌜False⌝ }

end CaseStudies.AlloyRlp
