module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- A valid semantic growth case with an existing four-word allocation. -/
theorem append_four_word_growth_model :
    decodeAppendU64 [1,2,3,4] [193,1] = ⟨[1,2,3,4,1], 2, 0⟩ ∧
    tierCVecCapacity 4 4 5 = 8 ∧ 2 + 8 * 4 = 34 := by decide

/-- Concrete accounting diagnostic for that first realloc. The reviewed
resource reserve does not dominate the allocator contract's coarse effective
request bound (which adds MaxAlignedAllocAlign). This is not an execution or
OOM counterexample: excluding the actual OOM outcome needs further proof. -/
theorem append_realloc_coarse_reserve_gap (h : HeapContext)
    (hb : h.budget = ⟨65536, 65536, 1, 1⟩) :
    tierCMaxRequest 34 = 2432 ∧ tierCPeakCount h 34 = 26 ∧
    tierCMappedReserve h 34 + tierCStepReserve h 34 = 182806528 ∧
    MallocngStepBound (64 + MaxAlignedAllocAlign) h.budget.peakCount = 2181054464 ∧
    tierCMappedReserve h 34 + tierCStepReserve h 34 <
      MallocngStepBound (64 + MaxAlignedAllocAlign) h.budget.peakCount := by
  simp only [tierCMappedReserve, tierCStepReserve, tierCPeakCost, tierCPeakCount,
    tierCAddedCost, tierCAddedCount, tierCMaxRequest, hb, MallocngBaseOverhead,
    MallocngLinearFactor, MallocngMinBlockCost, MallocngStepBound, MaxAlignedAllocAlign,
    pageAlignUp]
  decide

end CaseStudies.AlloyRlp.Proofs
