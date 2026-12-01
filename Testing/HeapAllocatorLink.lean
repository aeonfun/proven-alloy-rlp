module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorLink

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries
open CaseStudies.AlloyRlp.Proofs

/- Original .text alignments: memcpy is 16-aligned, ordinary allocator
functions are 4-aligned. Its padding is not treated as a source instruction. -/
example : (mallocngLib.blockLib 20).text.align = 4 ∧
    (alloyRlpHeapMultiLib.blockLib 41).text.align = 16 ∧
    (mallocngLib.blockLib 20).text.code.length = 396 ∧
    (alloyRlpHeapMultiLib.blockLib 41).text.code.length = 400 := by decide
example : (alloyRlpHeapMultiLib.blockLib 44).text.align = 4 ∧
    (alloyRlpHeapMultiLib.blockLib 49).text.align = 4 ∧
    (alloyRlpHeapMultiLib.blockLib 53).text.align = 4 ∧
    (alloyRlpHeapMultiLib.blockLib 57).text.align = 4 := by decide
example : heapAllocatorPlaceCheck (mallocngLib.blockLib 4).text
    (alloyRlpHeapMultiLib.blockLib 44).text = true := by decide
example : heapAllocatorPlaceCheck (mallocngLib.blockLib 20).text
    (alloyRlpHeapMultiLib.blockLib 41).text = false := by decide

/- Negative syntactic certificates are independent of patched-byte equality. -/
example : heapAllocatorPlaceCheck
    { (mallocngLib.blockLib 4).text with align := 8 }
    (alloyRlpHeapMultiLib.blockLib 44).text = false := by decide
example : heapAllocatorPlaceCheck
    { (mallocngLib.blockLib 4).text with
      relocs := [{ off := 2, kind := .jump26, sym := "__libc_malloc_impl" }] }
    (alloyRlpHeapMultiLib.blockLib 44).text = false := by decide
example : heapAllocatorPlaceCheck
    { (mallocngLib.blockLib 4).text with
      relocs := [{ off := 0, kind := .jump26, sym := "__libc_malloc_impl" },
        { off := 0, kind := .jump26, sym := "__libc_malloc_impl" }] }
    (alloyRlpHeapMultiLib.blockLib 44).text = false := by decide
example : heapAllocatorPlaceCheck
    { (mallocngLib.blockLib 4).text with symbols := [("malloc", 2)] }
    (alloyRlpHeapMultiLib.blockLib 44).text = false := by decide
example : heapAllocatorPlaceCheck
    { (mallocngLib.blockLib 4).text with externs := ["foreign_helper"] }
    (alloyRlpHeapMultiLib.blockLib 44).text = false := by decide
example : (List.range 24).all
    (fun i => decide ((mallocngLib.blockLib i).text.externs = [])) = true := by decide

example (mpl : MultiPlacement) (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    ∀ i ∈ heapAllocatorStockIndices,
      (mallocngLib.blockLib i).text.Placeable
        (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) :=
  heapAllocator_sparse_blocks_placeable mpl hp
example (mpl : MultiPlacement) (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    (mallocngLib.blockLib 20).text.Placeable
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) 20) :=
  heapAllocator_sparse_memcpy_placeable mpl hp
example (mpl : MultiPlacement) (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    RangesDisjoint ((heapAllocatorSparsePlacement mpl).base 1).toNat
      (mallocngLib.blockLib 1).text.code.length
      ((heapAllocatorSparsePlacement mpl).base 20).toNat
      (mallocngLib.blockLib 20).text.code.length :=
  heapAllocator_sparse_blocks_disjoint mpl hp 1 20 (by decide) (by decide) (by decide)
example (mpl : MultiPlacement) (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    RangesDisjoint ((heapAllocatorSparsePlacement mpl).base 20).toNat
      (mallocngLib.blockLib 20).text.code.length
      ((heapAllocatorSparsePlacement mpl).base 1).toNat
      (mallocngLib.blockLib 1).text.code.length :=
  heapAllocator_sparse_blocks_disjoint mpl hp 20 1 (by decide) (by decide) (by decide)

end CaseStudies.AlloyRlp.Testing
