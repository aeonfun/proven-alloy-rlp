module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/-! ## The restricted loader really is a restriction of the stock one

The upstream allocator entry proofs need `mallocngLib.CodeLoaded` for all 24 stock blocks, which
is unsatisfiable against the extracted object. These examples pin down that the replacement
predicate is the *same* notion of loading at a support list, and that the support list the
decoder needs is exactly the paired stock set — which the extraction supplies. -/

/- The full stock index list recovers the whole-library predicate, so nothing is lost by the
restriction: `heapStockLoaded` at all 24 indices is `mallocngLib.CodeLoaded`. -/
example (mpl : MultiPlacement) (m : Memory)
    (h : heapStockLoaded mpl (List.range 24) m) :
    ∀ i < 24, (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m :=
  fun i hi => h i (List.mem_range.mpr hi)

/- Conversely the whole-library fact restricts to any list, so the restricted statement is weaker,
not different. -/
example (mpl : MultiPlacement) (m : Memory) (L : List Nat)
    (h : ∀ i < 24, (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m)
    (hi : ∀ i ∈ L, i < 24) :
    heapStockLoaded mpl L m :=
  fun i hiL => h i (hi i hiL)

/- The support list the decoder's three entries need is the 20 exact-length pairs plus memcpy. -/
example : heapAllocatorStockIndices.length = 21 := by decide
example : heapAllocatorStockIndices.contains 2 = false := by decide
example : heapAllocatorStockIndices.contains 10 = false := by decide
example : heapAllocatorStockIndices.contains 20 = true := by decide

/- Every one of those 20 stock indices is genuinely paired with extracted code. -/
example : heapAllocatorBlocks.map Prod.fst =
    [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23] := by decide

end CaseStudies.AlloyRlp.Testing
