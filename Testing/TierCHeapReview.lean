module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

namespace CaseStudies.AlloyRlp
open Arm64 VerifiedLibraries.Mallocng

-- The fresh-output shape forces both raw-parts words, not just len <= cap.
example (data : BitVec 64) (capacity : Nat)
    (h : TierCFreshVecShape data 8 0 capacity) :
    data = 8#64 ∧ capacity = 0 := by
  have hc := h.1 rfl
  exact ⟨h.2 hc, hc⟩

example (h : HeapContext) :
    tierCVecStorage h 8#64 8 0 [] = emp := rfl

example (h : HeapContext) :
    tierCVecStorage h 1#64 1 0 [] = emp := rfl

-- Check the actual resource expressions on worst-case tiny-child populations.
-- Expected byte counts were independently calculated with integer arithmetic.
example (h : HeapContext) (hb : h.budget = mallocngZeroBudget) :
    tierCMappedReserve h 1024 + tierCStepReserve h 1024 = 1744015360 ∧
    tierCMappedReserve h 65536 + tierCStepReserve h 65536 = 103683297280 ∧
    tierCMappedReserve h 1048576 + tierCStepReserve h 1048576 = 1657043783680 := by
  simp only [tierCMappedReserve, tierCStepReserve, tierCPeakCost, tierCPeakCount,
    tierCAddedCost, tierCAddedCount, tierCMaxRequest, hb, mallocngZeroBudget,
    MallocngBaseOverhead, MallocngLinearFactor, MallocngStepBound,
    pageAlignUp]
  <;> decide

example (h : HeapContext) (hb : h.budget = mallocngZeroBudget) (hs : h.staticIvs = []) :
    tierCVirtualReserve h 1024 = 41802305536 ∧
    tierCVirtualReserve h 65536 = 11393412272128 ∧
    tierCVirtualReserve h 1048576 = 2359277340233728 := by
  simp only [tierCVirtualReserve, tierCMappedReserve, tierCStepReserve,
    tierCPeakCost, tierCPeakCount, tierCAddedCost, tierCAddedCount, tierCMaxRequest,
    hb, hs, mallocngZeroBudget, MallocngBaseOverhead, MallocngLinearFactor,
    MallocngStepBound, pageAlignUp]
  <;> decide

example : 103683297280 < 251 * 1024^3 ∧ 11393412272128 < 2^48 ∧
    251 * 1024^3 < 1657043783680 ∧ 2^48 < 2359277340233728 := by decide

end CaseStudies.AlloyRlp
