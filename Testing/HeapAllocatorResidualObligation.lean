module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorResidualObligation

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The decoder's three allocator entries, and that they are three distinct extracted blocks. -/
example : heapAllocatorEntries = [44, 52, 43] := rfl
example : (heapAllocatorEntries.eraseDups).length = 3 := by decide

/- Their closures are the sizes the residual obligation must span. -/
example : (heapEntryClosure [44]).length = 13 := by decide
example : (heapEntryClosure [52]).length = 17 := by decide
example : (heapEntryClosure [43]).length = 9 := by decide
example : (heapEntryClosure heapAllocatorEntries).length = 19 := by decide
example : (heapEntryClosure heapAllocatorEntries).all
    (fun i => heapPairedBlocks.contains i) = true := by decide

/- Loading is free: the library's own `CodeLoaded` gives all three entries, so the residual
obligation is about behaviour only. -/
example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (alloyRlpHeapMultiLib.blockProgram mpl 44).CodeLoaded m :=
  (heapAllocatorEntries_loaded hh).1

end CaseStudies.AlloyRlp.Testing
