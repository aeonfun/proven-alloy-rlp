module

import Arm64

/-!
Model-side witnesses for the native campaign's alignment discrepancies.

On the tested Neoverse-V3, these exact encodings complete at unaligned addresses
inside a 16-byte granule. The current model stops with an alignment exception.
These checks establish the model half of that observation.

The engine documents stricter alignment than FEAT_LSE2 for ordered loads and
atomics in `Arm64/Trusted/ISA/README.md`. No trusted semantics are changed here.
The store-exclusive failure oracle is initialized before execution, because an
isolated native STXR has no reservation. Alignment is checked before that oracle.
-/

open Arm64

private def rejectsUnaligned (word : BitVec 32) (base : Reg) : Bool :=
  let s := { (State.writeReg64 {} base 0x20000001#64) with exclFails := [true] }
  match decode word with
  | none => false
  | some inst => (execInst inst s).status == .Exception "alignment fault"

-- STLXR W0, W1, [X2]; LDAXR W3, [X0].
example : rejectsUnaligned 0x8800fc41#32 (.gpr 2#5) = true := by decide +kernel
example : rejectsUnaligned 0x885ffc03#32 (.gpr 0#5) = true := by decide +kernel
-- STXR W15, X17, [X1]; STLXR W15, X17, [X1].
example : rejectsUnaligned 0xc80f7c31#32 (.gpr 1#5) = true := by decide +kernel
example : rejectsUnaligned 0xc80ffc31#32 (.gpr 1#5) = true := by decide +kernel
-- LDXR X0, [X1]; LDAXR X0, [X2]; LDAR X8, [X0].
example : rejectsUnaligned 0xc85f7c20#32 (.gpr 1#5) = true := by decide +kernel
example : rejectsUnaligned 0xc85ffc40#32 (.gpr 2#5) = true := by decide +kernel
example : rejectsUnaligned 0xc8dffc08#32 (.gpr 0#5) = true := by decide +kernel
-- CASAL X0, X1, [X2]; LDADD X0, X0, [X1]; LDADDL X0, X0, [X1].
example : rejectsUnaligned 0xc8e0fc41#32 (.gpr 2#5) = true := by decide +kernel
example : rejectsUnaligned 0xf8200020#32 (.gpr 1#5) = true := by decide +kernel
example : rejectsUnaligned 0xf8600020#32 (.gpr 1#5) = true := by decide +kernel
