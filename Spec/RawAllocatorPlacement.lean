module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import CaseStudies.AlloyRlp.Generated.AlloyRlpTierCHeapPlacedObj

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64.Obj

/-- Index the retained Tier C allocator blocks using the Tier B allocator
vocabulary. This adapter asserts neither placement nor loading of Tier B's
Rust blocks. -/
def rawAllocatorHeapIndex (i : Nat) : Nat :=
  if i = 61 then 38 else if i = 62 then 39 else if 41 ≤ i ∧ i ≤ 59 then i - 22 else 0

/-- Placement adapter for the existing terminal allocator-OOM predicate.
Only the retained allocator indices are used by that predicate. -/
def rawAllocatorHeapPlacement (mpl : MultiPlacement) : MultiPlacement where
  base i := mpl.base (rawAllocatorHeapIndex i)
  ρ := mpl.ρ
  relax i := mpl.relax (rawAllocatorHeapIndex i)
  b2b i := mpl.b2b (rawAllocatorHeapIndex i)
  undefWeak := mpl.undefWeak

end CaseStudies.AlloyRlp
