module
public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The reviewed global nested budget funds every intermediate allocation
of the next child, including its transient old and new realloc buffers. -/
theorem nestedVec_child_error_funding (h : HeapContext) (n : Nat)
    (before : List (List UInt8)) (limit : Nat) (b : MallocngBudget)
    (hb : NestedVecBudgetState h n before b)
    (hsize : before.length + (before.map List.length).sum + limit ≤ n) :
    heapPeakCount { h with budget := b } ≤ tierCPeakCount h n ∧
    heapPeakCost { h with budget := b } limit ≤ tierCPeakCost h n := by
  have hbefore := nestedVecChildRequests_bounds before
  have hcap := tierCVecCapacity_fresh_bounds 4 (by decide) before.length
  have hoc : nestedVecOuterCount before.length ≤ 1 := by unfold nestedVecOuterCount; split <;> omega
  have hok : nestedVecOuterCost before.length ≤ 65536 + 48 * before.length + 96 := by
    unfold nestedVecOuterCost MallocngMinBlockCost
    split <;> omega
  rcases hb with ⟨hblc, hblk, hblo, hbhi, hbklo, hbkhi⟩
  constructor
  · have hr : b.liveCount + 4 ≤ h.budget.liveCount + tierCAddedCount n := by
      unfold tierCAddedCount
      omega
    unfold heapPeakCount tierCPeakCount at *
    dsimp only
    omega
  · have hr : b.liveCost + 4 * max (heapMaxRequest limit) MallocngMinBlockCost ≤
        h.budget.liveCost + tierCAddedCost n := by
      unfold tierCAddedCost tierCAddedCount tierCMaxRequest heapMaxRequest MallocngMinBlockCost at *
      omega
    unfold heapPeakCost tierCPeakCost at *
    dsimp only
    omega

end CaseStudies.AlloyRlp.Proofs
