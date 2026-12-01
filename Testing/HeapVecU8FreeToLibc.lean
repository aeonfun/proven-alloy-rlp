module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8FreeToLibc

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The `free` trampoline is four bytes with exactly one relocation, so the exact-state transport
runs a single instruction. -/
example : (alloyRlpHeapMultiLib.blockLib 43).text.code.length = 4 := by decide
example : (alloyRlpHeapMultiLib.blockLib 43).text.relocs.length = 1 := by decide
example : (alloyRlpHeapMultiLib.blockLib 43).text.relocs.head? =
    some { off := 0, kind := .jump26, sym := "__libc_free", addend := 0, localSym := false } := by
  decide

/- The trampoline's branch target is the extracted `__libc_free` block 46, and the trampoline sits
at block 43, so the exact-state transport really moves between two distinct real blocks. -/
example : lookupBlockSym "__libc_free" alloyRlpHeapMultiLib.blocks = some (46, 0) := by decide
example : lookupBlockSym "free" alloyRlpHeapMultiLib.blocks = some (43, 0) := by decide
example : (43 : Nat) ≠ 46 := by decide

/- The transport's post-state only changes the PC, so the documented exact-state form is the one
that keeps the decoder's `x0`/`lr`/`x19`. This pins the PC arithmetic the form relies on. -/
example [RlpHeapPlaced] (a b : BitVec 64) : a + (b - a) = b := by bv_arith

end CaseStudies.AlloyRlp.Testing
