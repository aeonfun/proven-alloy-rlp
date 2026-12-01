module

import CaseStudies.AlloyRlp.Spec.HeapContracts
import CaseStudies.AlloyRlp.Spec.AllocatorInterface

/-! Limits of the existing Tier B allocator abstraction. These are resource
and OOM-predicate countermodels, not executions or complete call witnesses.
They show why eliminating OOM needs tighter concrete allocator execution
proofs, rather than just simplifying HeapResourcesFit and MallocngOomCond.
The public no-OOM exports now use those tight concrete allocator proofs. -/

namespace CaseStudies.AlloyRlp.Testing
open Arm64 VerifiedLibraries.Mallocng

private def reserveContext : HeapContext :=
  { iface := mallocngIface, γ := 0, tp := 0#64, brkStart := 0#64,
    budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [] }

private def reserveState : State := { physMemAvail := 128 * 1024 * 1024 }

/-- Eight bytes is within the export envelope, but realloc's abstract
alignment allowance exceeds the entire available physical reserve. -/
example :
    heapMaxRequest 1 = 144 ∧
    heapStepReserve reserveContext 1 = 33583104 ∧
    heapMappedReserve reserveContext 1 + heapStepReserve reserveContext 1 = 113303552 ∧
    MallocngStepBound (8 + MaxAlignedAllocAlign) 0 = 2181050368 ∧
    8 ≤ heapMaxRequest 1 ∧
    reserveState.physMemAvail < MallocngStepBound (8 + MaxAlignedAllocAlign) 0 := by
  decide +kernel

/-- Resource fitting by itself does not contradict the allocator's loose
OOM condition, even with no memory or physical balance change. This does
not show a machine OOM: no allocator instruction is executed here. -/
example :
    HeapResourcesFit reserveContext 1 reserveState ∧
    MallocngOomCond Syscall.standard (8 + MaxAlignedAllocAlign) 0
      reserveState { reserveState with status := .OutOfMemory } := by
  constructor
  · refine ⟨by decide +kernel, by decide +kernel, ?_, by simp [reserveContext], by decide +kernel⟩
    intro a ha
    change (Option.none : Option Perm).mapped = true at ha
    contradiction
  · refine ⟨rfl, rfl, rfl, ⟨[], by decide, by decide, ?_⟩, ?_⟩
    · intro a ha
      exact Or.inl ha
    · intro _
      refine ⟨2^31, by decide +kernel, by decide +kernel, by decide +kernel, Or.inr ?_⟩
      decide +kernel

end CaseStudies.AlloyRlp.Testing
