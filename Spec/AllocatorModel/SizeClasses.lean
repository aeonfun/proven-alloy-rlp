/-
Copyright 2026 Google LLC

Model definitions copied from VerifiedLibraries/Mallocng/Proofs/SizeClasses.lean (Apache-2.0).
-/

module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib

set_option autoImplicit false

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
open AllocatorPrimitives

/-- Stock `musl` v1.2.5 `__malloc_size_classes[0..47]` (`48` entries, in `UNIT = 16`-byte multiples). -/
abbrev sizeClassUnits : List Nat := mallocngSizeClassUnits

/-- 4-byte `med_cnt_tab` (`[28, 24, 20, 32]`) in `alloc_group`. -/
abbrev medCntTabBytes : List (BitVec 8) := mallocngMedCntTabBytes

/-- 27-byte `small_cnt_tab` (`9 × 3` entries for `sc < 9`) in `alloc_group`. -/
abbrev smallCntTabBytes : List (BitVec 8) := mallocngSmallCntTabBytes

/-- `UNIT` multiple for size class `sc < 48` (`0` out of range). -/
def sizeClass (sc : Nat) : Nat :=
  sizeClassUnits.getD sc 0

/-- Physical slot stride in bytes (`UNIT * size_classes[sc] = 16 * sizeClass sc`). -/
def slotStride (sc : Nat) : Nat :=
  16 * sizeClass sc

/-- Maximum nominal user request capacity (`UNIT * size_classes[sc] - IB = 16 * sizeClass sc - 4`)
    fitting in a single slot of class `sc < 48`. -/
def nominalSlotCap (sc : Nat) : Nat :=
  16 * sizeClass sc - 4

end CaseStudies.AlloyRlp.AllocatorModel
