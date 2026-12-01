module

public import CaseStudies.AlloyRlp.Theorems.NonVacuityHeap
public import CaseStudies.AlloyRlp.Theorems.NonVacuityPure
public import CaseStudies.AlloyRlp.Theorems.NonVacuityExtra
public import CaseStudies.AlloyRlp.Theorems.NonVacuityAllocator
public import CaseStudies.AlloyRlp.Theorems.NonVacuityAlgebra
public import CaseStudies.AlloyRlp.Theorems.NonVacuityResources

/-! Kernel-checked non-vacuity certificates for every pre-existing public
AlloyRlp theorem. Heap certificates initialize the actual mallocng interface.
Machine certificates include placement, code loading, entry state and the full
spatial/resource precondition, then instantiate the corresponding theorem.
Algebraic certificates supply and check every logical premise directly. -/
