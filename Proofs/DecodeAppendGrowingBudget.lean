module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingLoop
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000

theorem append_block_count (capacity : Nat) :
    tierCBlockCount [8 * capacity] = if capacity = 0 then 0 else 1 := by
  by_cases hz : capacity = 0 <;> simp [tierCBlockCount, hz, Nat.mul_eq_zero]

theorem append_block_cost (capacity : Nat) :
    tierCBlockCost [8 * capacity] =
      if capacity = 0 then 0 else max (8 * capacity) VerifiedLibraries.Mallocng.MallocngMinBlockCost := by
  by_cases hz : capacity = 0 <;> simp [tierCBlockCost, hz, Nat.mul_eq_zero]

def AppendBudgetInvariant (h : HeapContext) (n original capacity : Nat) (b : MallocngBudget) : Prop :=
  tierCBlockCount [8 * original] ≤ h.budget.liveCount ∧
  tierCBlockCost [8 * original] ≤ h.budget.liveCost ∧
  b.liveCount = h.budget.liveCount - tierCBlockCount [8 * original] + tierCBlockCount [8 * capacity] ∧
  b.liveCost = h.budget.liveCost - tierCBlockCost [8 * original] + tierCBlockCost [8 * capacity] ∧
  h.budget.peakCount ≤ b.peakCount ∧ b.peakCount ≤ max h.budget.peakCount (h.budget.liveCount + 2) ∧
  h.budget.peakCost ≤ b.peakCost ∧ b.peakCost ≤ max h.budget.peakCost
    (h.budget.liveCost + 2 * max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost)

theorem appendBudgetInvariant_initial (h : HeapContext) (n capacity : Nat)
    (hc : tierCBlockCount [8 * capacity] ≤ h.budget.liveCount)
    (hb : tierCBlockCost [8 * capacity] ≤ h.budget.liveCost) :
    AppendBudgetInvariant h n capacity capacity h.budget := by
  unfold AppendBudgetInvariant
  exact ⟨hc, hb, by omega, by omega, Nat.le_refl _, Nat.le_max_left _ _,
    Nat.le_refl _, Nat.le_max_left _ _⟩

/-- Exactly one owned block is replaced. Historical peaks cover the temporary
old/new overlap without accumulating charges across later reallocations. -/
theorem appendBudgetInvariant_push (h : HeapContext) (n original capacity length : Nat)
    (b : MallocngBudget) (hi : AppendBudgetInvariant h n original capacity b)
    (ho : 8 * capacity ≤ tierCMaxRequest n)
    (hn : ¬length < capacity → 8 * max (2 * capacity) 4 ≤ tierCMaxRequest n) :
    AppendBudgetInvariant h n original (appendPushCapacity capacity length)
      (appendPushBudget capacity length b) := by
  by_cases hr : length < capacity
  · simpa only [appendPushCapacity, appendPushBudget, hr, ↓reduceIte] using hi
  · have hn := hn hr
    have hnew : max (2 * capacity) 4 ≠ 0 := by omega
    have hco : max (8 * capacity) VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤
        max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost :=
      Nat.max_le.mpr ⟨Nat.le_trans ho (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    have hcn : max (8 * max (2 * capacity) 4) VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤
        max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost :=
      Nat.max_le.mpr ⟨Nat.le_trans hn (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    unfold AppendBudgetInvariant at hi ⊢
    simp only [append_block_count, append_block_cost] at hi
    simp only [appendPushCapacity, appendPushBudget, hr, ↓reduceIte,
      appendGrowthBudget, append_block_count, append_block_cost, hnew, ↓reduceIte]
    by_cases hz : capacity = 0
    · simp only [hz, ↓reduceIte, mallocngAllocBudget, ite_true, Nat.mul_zero,
        show max 0 4 = 4 from rfl] at *
      omega
    · simp only [append_block_count, append_block_cost, hz, ↓reduceIte] at hi
      simp only [hz, ↓reduceIte, mallocngReallocBudget, ite_true]
      omega

/-- The complete finite push budget recurrence preserves the same envelope. -/
theorem appendBudgetInvariant_after (h : HeapContext) (n original bound capacity length count : Nat)
    (b : MallocngBudget) (hi : AppendBudgetInvariant h n original capacity b)
    (hc : capacity ≤ bound) (ht : 2 * (length + count) + 4 ≤ bound)
    (hr : length ≤ capacity) (hb : 8 * bound ≤ tierCMaxRequest n) :
    AppendBudgetInvariant h n original (appendCapacityAfter capacity length count)
      (appendBudgetAfter capacity length b count) := by
  induction count generalizing capacity length b with
  | zero => exact hi
  | succ count ih =>
    rw [appendCapacityAfter, appendBudgetAfter]
    apply ih _ _ _ (appendBudgetInvariant_push h n original capacity length b hi (by omega) ?_)
      (appendPushCapacity_bound capacity length (count + 1) bound hc ht (by omega))
      (by omega) (appendPushCapacity_room capacity length hr)
    intro hfull
    have hEq : length = capacity := by omega
    omega

/-- Every final budget clause in the unchanged reviewed append contract. -/
theorem appendBudgetInvariant_post (h : HeapContext) (n original capacity : Nat)
    (b : MallocngBudget) (hi : AppendBudgetInvariant h n original capacity b)
    (hr : 8 * capacity ≤ tierCMaxRequest n) :
    TierCHeapBudgetPost h n [8 * original] [8 * capacity] b := by
  have hcost := tierCAddedCost_two_blocks n
  have hc := tierCBlockCount_singleton_le (8 * capacity)
  have hadded : 8 ≤ tierCAddedCount n := by unfold tierCAddedCount; omega
  unfold AppendBudgetInvariant at hi
  unfold TierCHeapBudgetPost tierCPeakCount tierCPeakCost
  refine ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, ?_,
    hi.2.2.2.2.2.2.1, ?_, by omega, ?_, ?_⟩
  · omega
  · omega
  · simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using hr
  · intro request hm
    have he := List.mem_singleton.mp hm
    simpa only [he] using hr

end CaseStudies.AlloyRlp.Proofs
