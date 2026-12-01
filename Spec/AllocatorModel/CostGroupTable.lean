/-
Copyright 2026 Google LLC

Model definitions copied from VerifiedLibraries/Mallocng/Proofs/Cost/GroupTable.lean (Apache-2.0).
-/

module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib
public import CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs

set_option autoImplicit false

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
open AllocatorPrimitives

namespace Cost

/-- `small_cnt_tab[sc][i]` (`sc < 9`, `i < 3`), read from the frozen `.rodata` byte literal. -/
def smallCnt (sc i : Nat) : Nat :=
  (smallCntTabBytes.getD (3 * sc + i) 0#8).toNat

/-- `med_cnt_tab[sc & 3]`, read from the frozen `.rodata` byte literal. -/
def medCnt (sc : Nat) : Nat :=
  (medCntTabBytes.getD (sc % 4) 0#8).toNat

/-- `while (!(cnt & 1) && 4 * cnt > usage) cnt >>= 1` (fuel-bounded; `med_cnt_tab ≤ 32`). -/
def halveUsage : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | f + 1, u, c => if c % 2 = 0 ∧ 4 * c > u ∧ 0 < c then halveUsage f u (c / 2) else c

/-- `while (size * cnt >= 65536 * UNIT) cnt >>= 1` (fuel-bounded). -/
def halveSize : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | f + 1, size, c => if size * c ≥ 1048576 ∧ 0 < c then halveSize f size (c / 2) else c

/-- Slot count at the end of `alloc_group`'s table/halving selection (before the `cnt = 1` bump). -/
def cntRaw (sc u : Nat) : Nat :=
  if sc < 9 then
    if 4 * smallCnt sc 0 ≤ u then smallCnt sc 0
    else if 4 * smallCnt sc 1 ≤ u then smallCnt sc 1
    else smallCnt sc 2
  else halveSize 8 (slotStride sc) (halveUsage 8 u (medCnt sc))

/-- `if (cnt == 1 && size * cnt + UNIT <= pagesize / 2) cnt = 2`. -/
def cntBump (sc c : Nat) : Nat :=
  if c = 1 ∧ slotStride sc + 16 ≤ 2048 then 2 else c

/-- Slot count chosen by `alloc_group` before the root-path (`mmap`) reductions, at usage `u`. -/
def cntSel (sc u : Nat) : Nat := cntBump sc (cntRaw sc u)

/-- Root-path `sc & 3` reduction (`4 * cnt > usage`, not bouncing). -/
def reduceCnt (sc c : Nat) : Nat :=
  let size := slotStride sc
  if sc % 4 = 1 ∧ size * c > 8 * 4096 then 2
  else if sc % 4 = 2 ∧ size * c > 4 * 4096 then 3
  else if sc % 4 = 0 ∧ size * c > 8 * 4096 then 3
  else if sc % 4 = 0 ∧ size * c > 2 * 4096 then 5
  else c

/-- Worst-case root `mmap` length (bytes) of a group of class `sc` created at usage `u`
    (`0` when the group is nested). -/
def rootBytesAt (sc u : Nat) : Nat :=
  let size := slotStride sc
  let c := cntSel sc u
  if size * c + 16 ≤ 2048 then 0
  else
    let keep := (7 ≤ sc ∧ sc ≤ 38) ∨ (sc % 2 = 0 ∧ sc < 32)
    let c2 := if keep ∨ 4 * c ≤ u then c else reduceCnt sc c
    if ¬keep ∧ c2 ≤ 7 ∧ 2 * c2 > u ∧ 4 * 4096 ≤ size + 16 then pageAlignUp (size + 16)
    else pageAlignUp (size * c2 + 16)

/-- Cumulative maximum `max_{u ≤ U} rootBytesAt sc u` (monotone in `U`). -/
def grpMax (sc : Nat) : Nat → Nat
  | 0 => rootBytesAt sc 0
  | U + 1 => max (grpMax sc U) (rootBytesAt sc (U + 1))

/-- Per-group root-length bound at usage bound `U`: every mapped root group of a small class
    (`sc < 48`) maps at most `grpMax sc U` bytes. -/
def GroupsGrpBound (U : Nat) (groups : List GroupDesc) : Prop :=
  ∀ g ∈ groups, 0 < g.maplen → g.sc < 48 → g.maplen * 4096 ≤ grpMax g.sc U

end Cost

end CaseStudies.AlloyRlp.AllocatorModel
