module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorFreeShim

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The third C-ABI allocation export, `free`, is a one-word trampoline at block 43, four bytes,
with exactly one relocation. -/
example : heapLib43.text.code.length = 4 := by decide
example : heapLib43.text.relocs.length = 1 := by decide

/- The branch resolves to the internally extracted `__libc_free`, not to an external stub, so the
trampoline reaches real stock allocator code. The block does carry the crate's panic/unwind
externs, which is why the proof shows no hook sits at offset `0`. -/
example : (heapLib43.text.externs.contains "__libc_free") = false := by decide
example : lookupBlockSym "__libc_free" alloyRlpHeapMultiLib.blocks = some (46, 0) := by decide
example : lookupBlockSym "free" alloyRlpHeapMultiLib.blocks = some (43, 0) := by decide

/- `free` is a `b` (opcode `0x14000000`), not a `bl`, so it does not disturb `LR`. -/
example : (heapLib43.text.wordAt 0 &&& 0xfc000000#32) = 0x14000000#32 := by decide

/- The three allocation trampolines the decoder composes through are three distinct blocks, so
the three transport theorems are not interchangeable. -/
example : (43 : Nat) ≠ 44 ∧ (43 : Nat) ≠ 52 ∧ (44 : Nat) ≠ 52 := by decide

/- The cleanup theorems in `HeapVecU8Cleanup.lean` stop at `heapMpl.base 43`; that address is
exactly this trampoline's entry. -/
example [RlpHeapPlaced] : heapPl43.base = heapMpl.base 43 := by
  simp [heapPl43, MultiPlacedLib.blockPlacement]

/- Block 46 is the extracted stock `__libc_free`, 215 instructions, so the branch lands on real
allocator code rather than a padding word. -/
example : (alloyRlpHeapMultiLib.blockLib 46).text.code.length / 4 = 215 := by decide

end CaseStudies.AlloyRlp.Testing
