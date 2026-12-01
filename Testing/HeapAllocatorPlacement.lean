module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorPlacement

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent symbol-table checks on the extracted and stock libraries. -/
example : alloyRlpHeapMultiLib.blocks.length = 73 := by decide
example : mallocngLib.blocks.length = 24 := by decide

example : lookupBlockSym "calloc" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "__malloc_allzerop" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "memset" alloyRlpHeapMultiLib.blocks = none := by decide

example : lookupBlockSym "calloc" mallocngLib.blocks = some (2, 0) := by decide
example : lookupBlockSym "__malloc_allzerop" mallocngLib.blocks = some (10, 0) := by decide
example : lookupBlockSym "memset" mallocngLib.blocks = some (21, 0) := by decide

example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    ¬ mallocngLib.CodeLoaded mpl m := by
  intro ha
  exact heap_mallocng_codeLoaded_base_ne hh ha rfl

example {mpl alloc : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (ha : mallocngAddrsOfPlacement alloc = heapMallocngAddrs mpl) :
    ¬ mallocngLib.CodeLoaded alloc m :=
  heap_mallocng_codeLoaded_not_of_addrs_eq hh ha

end CaseStudies.AlloyRlp.Testing
