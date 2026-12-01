module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBridgeClosed

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The three absent stock blocks really are multi-instruction blocks, so the sparse construction's
fallback base cannot satisfy `blocks_disjoint`. -/
example : ((VerifiedLibraries.mallocngLib.blocks[2]'(by decide))).code.length = 224 := by decide
example : ((VerifiedLibraries.mallocngLib.blocks[10]'(by decide))).code.length = 364 := by decide
example : ((VerifiedLibraries.mallocngLib.blocks[21]'(by decide))).code.length = 260 := by decide

/- The sparse index leaves all three unmapped, which is why they collide at `mpl.base 0`. -/
example : heapAllocatorIndex 2 = none := by decide
example : heapAllocatorIndex 10 = none := by decide
example : heapAllocatorIndex 21 = none := by decide
example : heapAllocatorIndex 0 = some 42 := by decide
example : heapAllocatorIndex 9 = some 49 := by decide

/- The first instruction word of stock `calloc` is a `stp` prologue, so it can never be the same
word as the extraction's block-zero `0x0b` head. -/
example : (VerifiedLibraries.mallocngLib.blocks[2]'(by decide)).code.take 4 =
    [0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8] := by decide
example : (bytesOfWordLE (0xa9bd7bfd#32))[0]? = some 0xfd#8 := by decide
example : (0xfd#8 : BitVec 8) ≠ 0x0b#8 := by decide

/- None of the absent blocks appears in the extraction, in any block's symbol table. -/
example : lookupBlockSym "calloc" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "memset" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "__malloc_allzerop" alloyRlpHeapMultiLib.blocks = none := by decide

/- The 20 matched blocks are exactly the retained set, and their count plus memcpy leaves the
three absent ones out. -/
example : heapAllocatorBlocks.length = 20 := by decide
example : heapAllocatorStockIndices.length = 21 := by decide

end CaseStudies.AlloyRlp.Testing
