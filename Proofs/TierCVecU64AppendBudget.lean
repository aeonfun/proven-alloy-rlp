module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact live allocation and reviewed historical envelope after a prefix. -/
def TierCU64AppendBudgetState (h : HeapContext) (n used : Nat) (b : MallocngBudget) : Prop :=
  b.liveCount = h.budget.liveCount + (if used = 0 then 0 else 1) ∧
  b.liveCost = h.budget.liveCost +
    (if used = 0 then 0 else max (8 * tierCVecCapacity 4 0 used) MallocngMinBlockCost) ∧
  h.budget.peakCount ≤ b.peakCount ∧ b.peakCount ≤ tierCPeakCount h n ∧
  h.budget.peakCost ≤ b.peakCost ∧ b.peakCost ≤ tierCPeakCost h n

/-- A real push preserves the reviewed envelope, including both old and new
capacity costs at realloc. The sole numeric bound is the decoded-prefix count. -/
theorem tierCU64Append_budget_step (h : HeapContext) (n used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget)
    (hb : TierCU64AppendBudgetState h n used b) (hn : used + 1 ≤ n) :
    TierCU64AppendBudgetState h n (used + 1)
      (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) := by
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) used
  have hnext := tierCVecCapacity_fresh_bounds 4 (by decide) (used + 1)
  by_cases hz : used = 0
  · subst used
    simp [TierCU64AppendBudgetState, tierCU64AppendNextBudget, tierCU64GrowBudget,
      tierCVecCapacity, mallocngAllocBudget, MallocngMinBlockCost] at hb ⊢
    unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost at *
    omega
  · have hcap : tierCVecCapacity 4 0 used ≠ 0 := by omega
    have hnz : used + 1 ≠ 0 := by omega
    by_cases hf : used < tierCVecCapacity 4 0 used
    · have he : tierCVecCapacity 4 0 (used + 1) = tierCVecCapacity 4 0 used := by
        simp only [tierCVecCapacity, hf, ↓reduceIte]
      simpa only [TierCU64AppendBudgetState, tierCU64AppendNextBudget, hf, hz, hnz, he,
        ↓reduceIte] using hb
    · have he : used = tierCVecCapacity 4 0 used := by omega
      have hncap : tierCVecCapacity 4 0 (used + 1) = max (2 * tierCVecCapacity 4 0 used) 4 := by
        rw [tierCVecCapacity_fresh_step, ite_eq_left he, Nat.max_comm]
      simp only [TierCU64AppendBudgetState, tierCU64AppendNextBudget, tierCU64GrowBudget,
        hf, hcap, hz, hnz, ↓reduceIte, mallocngReallocBudget, hncap] at hb ⊢
      unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost at *
      omega

/-- Exact allocator history for any successful suffix retains all live and
peak fields. The bytes and values may be arbitrary; only their count matters. -/
theorem tierCU64AppendRunBudget_state (h : HeapContext) (n used : Nat)
    (bs : List (BitVec 8)) (values : List Nat) (b : MallocngBudget)
    (hb : TierCU64AppendBudgetState h n used b) (hn : used + values.length ≤ n) :
    TierCU64AppendBudgetState h n (used + values.length)
      (tierCU64AppendRunBudget used bs values b) := by
  induction values generalizing used bs b with
  | nil => simpa only [tierCU64AppendRunBudget, List.length_nil, Nat.add_zero] using hb
  | cons value rest ih =>
    have hs := tierCU64Append_budget_step h n used bs b hb (by simp only [List.length_cons] at hn; omega)
    have ht := ih (used + 1) (bs ++ ProofLib.unpack64 (BitVec.ofNat 64 value))
      (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) hs
      (by simp only [List.length_cons] at hn; omega)
    simpa only [tierCU64AppendRunBudget, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ht

/-- A fresh successful decoder history satisfies every unchanged reviewed
Tier C budget clause. No allocation-success or resource-fit premise is needed. -/
theorem tierCU64AppendRunBudget_reviewed_post (h : HeapContext) (n : Nat)
    (values : List Nat) (hn : values.length ≤ n) :
    TierCHeapBudgetPost h n [] [8 * tierCVecCapacity 4 0 values.length]
      (tierCU64AppendRunBudget 0 [] values h.budget) := by
  have hi : TierCU64AppendBudgetState h n 0 h.budget := by
    simp only [TierCU64AppendBudgetState, ↓reduceIte, Nat.add_zero, Nat.le_refl, true_and]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  have hs := tierCU64AppendRunBudget_state h n 0 [] values h.budget hi (by omega)
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have hcount : tierCBlockCount [8 * tierCVecCapacity 4 0 values.length] =
      if values.length = 0 then 0 else 1 := by
    by_cases hz : values.length = 0
    · simp [tierCBlockCount, hz, tierCVecCapacity]
    · have hcap : tierCVecCapacity 4 0 values.length ≠ 0 := by omega
      have hmul : 8 * tierCVecCapacity 4 0 values.length ≠ 0 := by omega
      simp [tierCBlockCount, hz, hmul]
  have hcost : tierCBlockCost [8 * tierCVecCapacity 4 0 values.length] =
      if values.length = 0 then 0 else max (8 * tierCVecCapacity 4 0 values.length) MallocngMinBlockCost := by
    by_cases hz : values.length = 0
    · simp [tierCBlockCost, hz, tierCVecCapacity]
    · have hcap : tierCVecCapacity 4 0 values.length ≠ 0 := by omega
      have hmul : 8 * tierCVecCapacity 4 0 values.length ≠ 0 := by omega
      simp [tierCBlockCost, hz, hmul]
  simp only [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, List.filter_nil,
    List.length_nil, List.map_nil, List.sum_nil, Nat.zero_le, Nat.sub_zero, true_and] at ⊢
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [TierCU64AppendBudgetState, Nat.zero_add] at hs
  refine ⟨?_, ?_, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, ?_, ?_, ?_⟩
  · change _ = h.budget.liveCount + tierCBlockCount _
    rw [hcount]; exact hs.1
  · change _ = h.budget.liveCost + tierCBlockCost _
    rw [hcost]; exact hs.2.1
  · change tierCBlockCount _ ≤ tierCAddedCount n
    rw [hcount]; unfold tierCAddedCount; split <;> omega
  · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold tierCMaxRequest; omega
  · intro request hr
    simp only [List.mem_singleton] at hr
    subst request
    unfold tierCMaxRequest; omega
/-- Exact live allocation and reviewed historical envelope after a prefix. -/
def TierCU64AppendFundingState (h : HeapContext) (n used : Nat) (b : MallocngBudget) : Prop :=
  b.liveCount = h.budget.liveCount + (if used = 0 then 0 else 1) ∧
  b.liveCost = h.budget.liveCost +
    (if used = 0 then 0 else max (8 * tierCVecCapacity 4 0 used) MallocngMinBlockCost) ∧
  h.budget.peakCount ≤ b.peakCount ∧ b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n) ∧
  h.budget.peakCost ≤ b.peakCost ∧ b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)

/-- A real push preserves the reviewed envelope, including both old and new
capacity costs at realloc. The sole numeric bound is the decoded-prefix count. -/
theorem tierCU64Append_funding_step (h : HeapContext) (n used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget)
    (hb : TierCU64AppendFundingState h n used b) (hn : used + 1 ≤ n) :
    TierCU64AppendFundingState h n (used + 1)
      (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) := by
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) used
  have hnext := tierCVecCapacity_fresh_bounds 4 (by decide) (used + 1)
  by_cases hz : used = 0
  · subst used
    simp [TierCU64AppendFundingState, tierCU64AppendNextBudget, tierCU64GrowBudget,
      tierCVecCapacity, mallocngAllocBudget, MallocngMinBlockCost] at hb ⊢
    simp only [tierCFundingPeakCount, tierCFundingPeakCost, tierCFundingAddedCost,
        tierCFundingAddedCount, tierCU64DecodeFundingProfile, MallocngMinBlockCost] at *
    omega
  · have hcap : tierCVecCapacity 4 0 used ≠ 0 := by omega
    have hnz : used + 1 ≠ 0 := by omega
    by_cases hf : used < tierCVecCapacity 4 0 used
    · have he : tierCVecCapacity 4 0 (used + 1) = tierCVecCapacity 4 0 used := by
        simp only [tierCVecCapacity, hf, ↓reduceIte]
      simpa only [TierCU64AppendFundingState, tierCU64AppendNextBudget, hf, hz, hnz, he,
        ↓reduceIte] using hb
    · have he : used = tierCVecCapacity 4 0 used := by omega
      have hncap : tierCVecCapacity 4 0 (used + 1) = max (2 * tierCVecCapacity 4 0 used) 4 := by
        rw [tierCVecCapacity_fresh_step, ite_eq_left he, Nat.max_comm]
      simp only [TierCU64AppendFundingState, tierCU64AppendNextBudget, tierCU64GrowBudget,
        hf, hcap, hz, hnz, ↓reduceIte, mallocngReallocBudget, hncap] at hb ⊢
      simp only [tierCFundingPeakCount, tierCFundingPeakCost, tierCFundingAddedCost,
        tierCFundingAddedCount, tierCU64DecodeFundingProfile, MallocngMinBlockCost] at *
      omega


end CaseStudies.AlloyRlp.Proofs
