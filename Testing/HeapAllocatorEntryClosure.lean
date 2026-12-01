module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorEntryClosure

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The decoder's three allocator entries and their direct-call closures, as computed from the actual
extracted relocation tables. -/
example : heapEntryClosure [43] = [43, 46, 45, 62, 42, 59, 61, 54, 56] := by decide
example : heapEntryClosure [44] =
    [44, 49, 62, 42, 55, 47, 61, 59, 48, 56, 54, 41, 57] := by decide
example : heapEntryClosure [52] =
    [52, 53, 49, 41, 46, 42, 58, 62, 55, 47, 61, 59, 48, 45, 56, 54, 57] := by decide

/- The closures are stable: an extra round of successors adds nothing, which is what makes the
bounded fuel sound for these entries. -/
example : heapEntrySuccs 43 = [46] := by decide
example : heapEntrySuccs 44 = [49] := by decide
example : heapEntrySuccs 52 = [53] := by decide
example : (heapEntrySuccs 41).length = 0 := by decide

/- The union closure has 19 blocks and stays inside the 21 paired blocks. -/
example : (heapEntryClosure [43, 44, 52]).length = 19 := by decide
example : (heapEntryClosure [43, 44, 52]).all (fun i => heapPairedBlocks.contains i) = true := by
  decide
example : heapPairedBlocks.length = 21 := by decide

/- The three absent stock blocks are genuinely absent from the extraction, both as symbols and as
successors, while stock still has its own multi-instruction `calloc` block. -/
example : lookupBlockSym "calloc" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "__malloc_allzerop" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "memset" alloyRlpHeapMultiLib.blocks = none := by decide
example : ((VerifiedLibraries.mallocngLib.blocks[2]'(by decide))).code.length = 224 := by decide

/- The memcpy pairing is present in the closure (block 41), so the closure does exercise the one
prefix-only match, not just exact-length matches. -/
example : (heapEntryClosure [43, 44, 52]).contains 41 = true := by decide
example : (heapEntryClosure [43, 44, 52]).contains 20 = false := by decide

end CaseStudies.AlloyRlp.Testing
