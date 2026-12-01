module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCode

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj VerifiedLibraries
open CaseStudies.AlloyRlp.Proofs

/- Independent symbol anchors, rather than only agreement with the new map. -/
example : lookupBlockSym "__errno_location" alloyRlpHeapMultiLib.blocks = some (42, 0) := by decide
example : lookupBlockSym "free" alloyRlpHeapMultiLib.blocks = some (43, 0) := by decide
example : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
example : lookupBlockSym "realloc" alloyRlpHeapMultiLib.blocks = some (52, 0) := by decide
example : lookupBlockSym "alloc_slot [musl_heap]" alloyRlpHeapMultiLib.blocks = some (48, 0) := by decide
example : lookupBlockSym "memcpy" alloyRlpHeapMultiLib.blocks = some (41, 0) := by decide

example : heapAllocatorBlocks.length = 20 ∧
    heapAllocatorStockIndices.length = 21 ∧ heapAllocatorHeapIndices.length = 21 := by decide
example : heapAllocatorStockIndices.Nodup ∧ heapAllocatorHeapIndices.Nodup := by decide
example : ¬ heapAllocatorStockIndices.contains 2 ∧
    ¬ heapAllocatorStockIndices.contains 10 ∧ ¬ heapAllocatorStockIndices.contains 21 := by decide

example : heapAllocatorSym "___errno_location" = "__errno_location" ∧
    heapAllocatorSym "default_malloc" = "default_malloc [musl_heap]" ∧
    heapAllocatorSym "__malloc_context" = "__malloc_context" := by decide
/- The renaming really is not globally injective; no proof may rely on that. -/
example : "alloc_slot" ≠ "alloc_slot [musl_heap]" ∧
    heapAllocatorSym "alloc_slot" = heapAllocatorSym "alloc_slot [musl_heap]" := by decide

example : (mallocngLib.blockLib 20).text.code.length = 396 ∧
    (alloyRlpHeapMultiLib.blockLib 41).text.code.length = 400 := by decide
example : (mallocngLib.blockLib 20).text.code =
    (alloyRlpHeapMultiLib.blockLib 41).text.code.take 396 := by decide
/- Independently checked against the original musl object: RET, then zero padding. -/
example : (alloyRlpHeapMultiLib.blockLib 41).text.wordAt 392 = 0xd65f03c0#32 ∧
    (alloyRlpHeapMultiLib.blockLib 41).text.code.drop 396 = [0#8, 0#8, 0#8, 0#8] := by decide

/- Negative certificates catch both bytes and relocation-target changes. -/
example : heapAllocatorTextCheck (mallocngLib.blockLib 3).text
    { (alloyRlpHeapMultiLib.blockLib 43).text with
      code := [(0 : BitVec 8), 0, 0, 0] } = false := by decide
example : heapAllocatorTextCheck (mallocngLib.blockLib 3).text
    { (alloyRlpHeapMultiLib.blockLib 43).text with
      relocs := [{ off := 0, kind := .jump26, sym := "calloc" }] } = false := by decide
example : heapAllocatorTextCheck (mallocngLib.blockLib 1).text
    (alloyRlpHeapMultiLib.blockLib 56).text = true := by decide
example : heapAllocatorBranchesClosed alloyRlpHeapMultiLib
    (heapAllocatorHeapIndices.filter (· != 49)) = false := by decide

/- Real placement-generic results, including every linker flag and every
existing memory satisfying the original extracted-code loading premise. -/
example (i k : Nat) (hik : (i, k) ∈ heapAllocatorBlocks) (pl : Placement) :
    (mallocngLib.blockLib i).text.patched
        (heapAllocatorTextPlacement (alloyRlpHeapMultiLib.blockLib k).text pl) =
      (alloyRlpHeapMultiLib.blockLib k).text.patched pl :=
  heapAllocator_blocks_patched i k hik pl

example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (heapAllocatorBlockProgram mpl i k).CodeLoaded m :=
  heapAllocator_block_codeLoaded hh i k hik

example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (heapAllocatorBlockProgram mpl 20 41).CodeLoaded m :=
  heapAllocator_memcpy_codeLoaded hh

example (srcPl dstPl : Placement) :
    (mallocngLib.blockLib 20).text.patched srcPl =
      ((alloyRlpHeapMultiLib.blockLib 41).text.patched dstPl).take 396 :=
  heapAllocator_memcpy_prefix srcPl dstPl

example : heapAllocatorBranchesClosed mallocngLib heapAllocatorStockIndices = true ∧
    heapAllocatorBranchesClosed alloyRlpHeapMultiLib heapAllocatorHeapIndices = true :=
  ⟨heapAllocator_stock_branches_closed, heapAllocator_heap_branches_closed⟩

end CaseStudies.AlloyRlp.Testing
