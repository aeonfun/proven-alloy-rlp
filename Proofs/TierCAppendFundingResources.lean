module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingBudget
public import CaseStudies.AlloyRlp.Proofs.TierCU64DecodeResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option Elab.async false

/-- The existing append capacity envelope fits the fixed-count funding request.
Entry capacity is already included in the public resource index. -/
theorem appendLoopCapacityBound_funding_request (capacity wire : Nat) :
    8 * appendLoopCapacityBound capacity wire ≤
      tierCFundingMaxRequest (tierCU64DecodeFundingProfile (wire + 8 * capacity)) := by
  simp only [tierCFundingMaxRequest, tierCU64DecodeFundingProfile]
  unfold appendLoopCapacityBound
  omega

/-- VA room supplies machine-size guards even at very large wire indices. -/
theorem appendLoopCapacityBound_funding_resources (h : HeapContext) (capacity wire : Nat)
    (s : State)
    (hf : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (wire + 8 * capacity)) s) :
    appendLoopCapacityBound capacity wire < 2^59 ∧
    8 * appendLoopCapacityBound capacity wire ≤ MallocngMaxAllocSize := by
  have hb := appendLoopCapacityBound_funding_request capacity wire
  have hv : tierCFundingMaxRequest (tierCU64DecodeFundingProfile (wire + 8 * capacity)) ≤
      tierCFundingVirtualReserve h (tierCU64DecodeFundingProfile (wire + 8 * capacity)) := by
    have hk : tierCFundingMaxRequest (tierCU64DecodeFundingProfile (wire + 8 * capacity)) ≤
        tierCFundingPeakCost h (tierCU64DecodeFundingProfile (wire + 8 * capacity)) := by
      simp only [tierCFundingMaxRequest, tierCFundingPeakCost, tierCFundingAddedCost,
        tierCU64DecodeFundingProfile]
      omega
    unfold tierCFundingVirtualReserve tierCFundingMappedReserve MallocngLinearFactor
    omega
  have hp := hf.1
  have hs := hf.2.2.2.2
  constructor <;> omega

/-- Reuse the exact proved push-budget recurrence with a tighter auxiliary
request index. This bounds all successful prefixes and reached error calls;
it does not accumulate a block charge per wire item. -/
theorem appendBudgetAfter_funding_peaks (h : HeapContext) (capacity length wire count : Nat)
    (hc : tierCBlockCount [8 * capacity] ≤ h.budget.liveCount)
    (hk : tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
    (hl : length ≤ capacity) (hn : count ≤ wire) :
    (appendBudgetAfter capacity length h.budget count).peakCount ≤
      tierCFundingPeakCount h (tierCU64DecodeFundingProfile (wire + 8 * capacity)) ∧
    (appendBudgetAfter capacity length h.budget count).peakCost ≤
      tierCFundingPeakCost h (tierCU64DecodeFundingProfile (wire + 8 * capacity)) := by
  let n := wire + 8 * capacity
  let index := n / 4 + 1
  have hr : 8 * appendLoopCapacityBound capacity wire ≤ tierCMaxRequest index := by
    dsimp only [index, n]
    unfold appendLoopCapacityBound tierCMaxRequest
    omega
  have hi := appendBudgetInvariant_after h index capacity (appendLoopCapacityBound capacity wire)
    capacity length count h.budget (appendBudgetInvariant_initial h index capacity hc hk)
    (by unfold appendLoopCapacityBound; omega) (by unfold appendLoopCapacityBound; omega) hl hr
  rcases hi with ⟨_, _, _, _, _, hcount, _, hcost⟩
  have hmax : 2 * max (tierCMaxRequest index) VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤
      32 * n + 131136 := by
    dsimp only [index]
    unfold tierCMaxRequest VerifiedLibraries.Mallocng.MallocngMinBlockCost
    omega
  simp only [tierCFundingPeakCount, tierCFundingPeakCost, tierCFundingAddedCount,
    tierCFundingAddedCost, tierCU64DecodeFundingProfile]
  dsimp only [n] at hmax
  constructor <;> omega

end CaseStudies.AlloyRlp.Proofs
