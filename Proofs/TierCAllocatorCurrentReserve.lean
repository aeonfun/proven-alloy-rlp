module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAvailableComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- At a current call boundary, actual conservation and the current dynamic
RW cover convert the original reviewed physical allowance into two transient
step reserves. Historical mappings are not charged again. These are internal
execution invariants, not additional preconditions of the reviewed exports. -/
theorem tierCAllocator_current_step_reserve (h : HeapContext) (n : TierCFundingProfile)
    (sInit current : State) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw current = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem current.mem ivs) :
    2 * tierCFundingStepReserve h n ≤ current.physMemAvail := by
  have hrw := heap_rwBytes_le_of_cover sInit.mem current.mem ivs hcover
  have hc := Nat.mul_le_mul_left MallocngLinearFactor hpeak
  have hr := hf.2.1
  unfold tierCFundingPhysicalReserve at hr
  unfold physPlusRw at hconserve
  omega

/-- The metadata page fits inside the unchanged reviewed step envelope for
all input sizes and all entry budgets. -/
theorem tierCAllocator_page_le_step_reserve (h : HeapContext) (n : TierCFundingProfile) :
    4096 ≤ tierCFundingStepReserve h n := by
  unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
  omega

/-- Discharge the actual metadata page promotion's local physical obligation
from the original reviewed resources and the actual current-state invariants.
VA coverage alone is not used to infer physical availability. -/
theorem tierCAllocator_current_page_reserve (h : HeapContext) (n : TierCFundingProfile)
    (sInit current : State) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw current = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem current.mem ivs) :
    4096 ≤ current.physMemAvail := by
  have hs := tierCAllocator_current_step_reserve h n sInit current b ivs
    hf hpeak hsum hconserve hcover
  have hp := tierCAllocator_page_le_step_reserve h n
  omega

end CaseStudies.AlloyRlp.Proofs
