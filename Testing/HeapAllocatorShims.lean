module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorShims

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The two C-ABI allocation exports are genuinely one-word trampolines: `malloc` at block 44 and
`realloc` at block 52, four bytes each. -/
example : heapLib44.text.code.length = 4 := by decide
example : heapLib52.text.code.length = 4 := by decide
example : heapLib44.text.relocs.length = 1 := by decide
example : heapLib52.text.relocs.length = 1 := by decide

/- The branch targets are block symbols of this same multi-block library, so they resolve
internally and appear as no external stub: the trampoline reaches real extracted code, not a
trusted hook. (The two blocks do carry the crate's panic/unwind externs in their `externs` list,
which is why the proofs must show no hook sits at offsets `0` and `4`.) -/
example : (heapLib44.text.externs.contains "__libc_malloc_impl") = false := by decide
example : (heapLib52.text.externs.contains "__libc_realloc") = false := by decide
example : (heapLib44.text.externs.contains "__libc_realloc") = false := by decide
example : heapLib44.text.symbols.length = 2 := by decide
example : heapLib52.text.symbols.length = 1 := by decide

/- Both exports are addressable as block symbols at offset 0, which is what
`heapVecU8_finish_to_malloc` / `_to_realloc` rely on when they stop at these entries. -/
example : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
example : lookupBlockSym "realloc" alloyRlpHeapMultiLib.blocks = some (52, 0) := by decide
example : lookupBlockSym "__libc_malloc_impl" alloyRlpHeapMultiLib.blocks = some (49, 0) := by
  decide
example : lookupBlockSym "__libc_realloc" alloyRlpHeapMultiLib.blocks = some (53, 0) := by decide

/- The trampolines are one unconditional branch each (`b`, opcode `0x14000000`), not a `bl`, so
they do not disturb `LR`: the caller's return address passes straight to the stock allocator. -/
example : (heapLib44.text.wordAt 0 &&& 0xfc000000#32) = 0x14000000#32 := by decide
example : (heapLib52.text.wordAt 0 &&& 0xfc000000#32) = 0x14000000#32 := by decide

/- The `malloc` and `realloc` exports are distinct blocks, so the two theorems are not
interchangeable. -/
example : (44 : Nat) ≠ 52 := by decide

end CaseStudies.AlloyRlp.Testing
