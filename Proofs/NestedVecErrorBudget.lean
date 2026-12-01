module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A malformed child can grow and free its temporary vector. Charging only
its actual remaining input retains the unchanged global nested envelope. -/
theorem nestedVec_failed_child_budget (h : HeapContext) (n : Nat)
    (before : List (List UInt8)) (remaining : Nat) (b after : MallocngBudget)
    (hb : NestedVecBudgetState h n before b)
    (hsize : before.length + (before.map List.length).sum + remaining ≤ n)
    (hf : HeapBudgetPost { h with budget := b } remaining 0 after) :
    NestedVecBudgetState h n before after := by
  have hbefore := nestedVecChildRequests_bounds before
  dsimp only at hbefore
  have hcap := tierCVecCapacity_fresh_bounds 4 (by decide) before.length
  have hoc : nestedVecOuterCount before.length ≤ 1 := by unfold nestedVecOuterCount; split <;> omega
  have hok : nestedVecOuterCost before.length ≤ 65536 + 48 * before.length + 96 := by
    unfold nestedVecOuterCost MallocngMinBlockCost
    split <;> omega
  rcases hb with ⟨hblc, hblk, hblo, hbhi, hbklo, hbkhi⟩
  simp only [HeapBudgetPost, ↓reduceIte, Nat.add_zero, heapPeakCount, heapPeakCost] at hf
  have hcount : after.peakCount ≤ tierCPeakCount h n := by
    have hr : b.liveCount + 4 ≤ h.budget.liveCount + tierCAddedCount n := by
      unfold tierCAddedCount
      omega
    unfold tierCPeakCount at hbhi ⊢
    omega
  have hcost : after.peakCost ≤ tierCPeakCost h n := by
    have hr : b.liveCost + 4 * max (heapMaxRequest remaining) MallocngMinBlockCost ≤
        h.budget.liveCost + tierCAddedCost n := by
      unfold tierCAddedCost tierCAddedCount tierCMaxRequest heapMaxRequest MallocngMinBlockCost at *
      omega
    unfold tierCPeakCost at hbkhi ⊢
    omega
  exact ⟨hf.1.trans hblc, hf.2.1.trans hblk,
    Nat.le_trans hblo hf.2.2.1, hcount, Nat.le_trans hbklo hf.2.2.2.2.1, hcost⟩

/-- Exact root capacity request fields at every reviewed outer-loop count. -/
theorem nestedVecDecodedRequests_fields (values : List (List UInt8)) :
    let requests := 24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values
    tierCBlockCount requests = nestedVecOuterCount values.length + tierCBlockCount (nestedVecChildRequests values) ∧
    tierCBlockCost requests = nestedVecOuterCost values.length + tierCBlockCost (nestedVecChildRequests values) := by
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  by_cases hz : values.length = 0
  · simp [tierCBlockCount_cons, tierCBlockCost_cons, hz, tierCVecCapacity, nestedVecOuterCount, nestedVecOuterCost]
  · have hcap : 24 * tierCVecCapacity 4 0 values.length ≠ 0 := by omega
    simp [tierCBlockCount_cons, tierCBlockCost_cons, hcap, nestedVecOuterCount, nestedVecOuterCost, hz]

/-- Arbitrarily grown accepted children and the outer buffer are all freed
on error. The exact current live fields disappear, while real historical
peaks satisfy the existing global reviewed error post. -/
theorem nestedVec_error_cleanup_budget (h : HeapContext) (n : Nat)
    (children : List (List UInt8 × TierCAllocation)) (b : MallocngBudget)
    (hb : NestedVecBudgetState h n (children.map Prod.fst) b)
    (hc : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length) :
    TierCHeapBudgetPost h n [] []
      (nestedDecodedErrorBudget (tierCVecCapacity 4 0 children.length) children b) := by
  have hm := nestedVecChildRequests_metadata children hc
  have hr := nestedVecDecodedRequests_fields (children.map Prod.fst)
  dsimp only at hr
  simp only [List.length_map] at hr hb
  unfold NestedVecBudgetState at hb
  simp only [List.length_map] at hb
  have hf := nestedDecodedErrorBudget_released (tierCVecCapacity 4 0 children.length) children h.budget b
    (by rw [hm]; omega) (by rw [hm]; omega)
  dsimp only at hf
  simp only [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, List.filter_nil,
    List.length_nil, List.map_nil, List.sum_nil, Nat.zero_le, Nat.sub_zero,
    List.not_mem_nil, false_implies, forall_const, true_and, and_true, Nat.add_zero]
  rcases hb with ⟨_, _, hpclo, hpchi, hpklo, hpkhi⟩
  exact ⟨hf.1, hf.2.1, by omega, by omega, by omega, by omega⟩

end CaseStudies.AlloyRlp.Proofs
