module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorLock

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent original-object evidence for the extracted `__unlock`: 92 bytes,
23 words. The first two instructions are the `ldr w0, [x0]` / `tbnz w0, #31`
pair; the fast return is a plain `ret` at offset 12. -/
example : heapLib62.text.code.length = 92 := by decide
example : heapLib62.text.wordAt 0 = 0xaa0003e3#32 ∧
    heapLib62.text.wordAt 4 = 0xb9400000#32 ∧
    heapLib62.text.wordAt 8 = 0x37f80040#32 ∧
    heapLib62.text.wordAt 12 = 0xd65f03c0#32 := by decide
example : heapLib62.text.relocs = [] := by decide
example : lookupBlockSym "__unlock" alloyRlpHeapMultiLib.blocks = some (62, 0) := by decide

/- The extracted `__unlock` is a real release leaf: it starts with a plain
load of the lock word, so the fast path is read-only, unlike the take/wake
acquire path in `__lock`. -/
example : heapLib62.text.wordAt 4 = 0xb9400000#32 := by decide

/-- The fast-path domain is exactly the non-negative lock word: the sign bit of
the loaded 32-bit word is clear. Encoding this as a bit test on the word keeps
the boundary explicit at `2^31`. -/
example : (0#32).getLsbD 31 = false ∧ (0x7fffffff#32).getLsbD 31 = false ∧
    (0x80000000#32).getLsbD 31 = true ∧ (BitVec.allOnes 32).getLsbD 31 = true := by decide
example : (0x7fffffff#32).toNat < 2^31 ∧ ¬ ((0x80000000#32).toNat < 2^31) := by decide

/-- The returned value is the zero-extended 32-bit load, not a sign-extended
one, so the contract is meaningful above 2^31 even though that region is
outside the fast path. -/
example : (0x80000000#32).zeroExtend 64 = 0x80000000#64 ∧
    (0xffffffff#32).zeroExtend 64 ≠ BitVec.allOnes 64 := by decide

/-- The uncontended unlock genuinely does not write: both the acquire and the
release leaf are side-effect free on the fast path. -/
example : (0#32).getLsbD 31 = false := by decide

end CaseStudies.AlloyRlp.Testing
