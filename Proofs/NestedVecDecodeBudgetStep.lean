module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeBudgetBounds

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Live requests describe only current allocations. Historical peaks also
include the temporary old/new buffers of real child and outer reallocations. -/
def NestedVecBudgetState (h : HeapContext) (n : Nat) (values : List (List UInt8))
    (b : MallocngBudget) : Prop :=
  b.liveCount = h.budget.liveCount + nestedVecOuterCount values.length +
    tierCBlockCount (nestedVecChildRequests values) ∧
  b.liveCost = h.budget.liveCost + nestedVecOuterCost values.length +
    tierCBlockCost (nestedVecChildRequests values) ∧
  h.budget.peakCount ≤ b.peakCount ∧ b.peakCount ≤ tierCPeakCount h n ∧
  h.budget.peakCost ≤ b.peakCost ∧ b.peakCost ≤ tierCPeakCost h n

/-- One full child history followed by the real outer insertion preserves
the unchanged global Tier C envelope, using only wire-derived size bounds. -/
theorem nestedVec_budget_step (h : HeapContext) (n : Nat)
    (before : List (List UInt8)) (value : List UInt8) (b : MallocngBudget)
    (hb : NestedVecBudgetState h n before b)
    (hsize : before.length + (before.map List.length).sum + 1 + value.length ≤ n) :
    NestedVecBudgetState h n (before ++ [value])
      (nestedVecPushBudget (tierCVecCapacity 4 0 before.length) before.length
        (nestedChildRunBudget 0 [] value b)) := by
  let cb := nestedChildRunBudget 0 [] value b
  let next := nestedVecPushBudget (tierCVecCapacity 4 0 before.length) before.length cb
  have hc := nestedChildRunBudget_live h value b
  have hp := nestedVecPushBudget_live before.length cb (by dsimp [cb]; unfold NestedVecBudgetState at hb; omega)
    (by dsimp [cb]; unfold NestedVecBudgetState at hb; omega)
  dsimp only at hc hp
  have hchild := nestedChildRunBudget_post { h with budget := b } value.length 0 [] value b
    (by simp) (by simp) (by simp)
    (by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega) (by simp)
  simp only [HeapBudgetPost, heapPeakCount, heapPeakCost] at hchild
  have hbefore := nestedVecChildRequests_bounds before
  have hafter := nestedVecChildRequests_bounds (before ++ [value])
  dsimp only at hbefore hafter
  have hcap := tierCVecCapacity_fresh_bounds 4 (by decide) before.length
  have hoc : nestedVecOuterCount before.length ≤ 1 := by unfold nestedVecOuterCount; split <;> omega
  have hok : nestedVecOuterCost before.length ≤ 65536 + 48 * before.length + 96 := by
    unfold nestedVecOuterCost MallocngMinBlockCost
    split <;> omega
  have hac : tierCBlockCount (nestedVecChildRequests (before ++ [value])) =
      tierCBlockCount (nestedVecChildRequests before) +
        (if tierCVecCapacity 8 0 value.length = 0 then 0 else 1) := by
    by_cases hz : tierCVecCapacity 8 0 value.length = 0 <;>
      simp [nestedVecChildRequests, tierCBlockCount, hz]
  have hak : tierCBlockCost (nestedVecChildRequests (before ++ [value])) =
      tierCBlockCost (nestedVecChildRequests before) +
        (if tierCVecCapacity 8 0 value.length = 0 then 0 else max (tierCVecCapacity 8 0 value.length) MallocngMinBlockCost) := by
    by_cases hz : tierCVecCapacity 8 0 value.length = 0 <;>
      simp [nestedVecChildRequests, tierCBlockCost, hz]
  have hlen : (before ++ [value]).length = before.length + 1 := by simp
  have hsum : ((before ++ [value]).map List.length).sum = (before.map List.length).sum + value.length := by simp
  rw [hlen, hsum] at hafter
  rcases hb with ⟨hblc, hblk, hblo, hbhi, hbklo, hbkhi⟩
  have hclc : cb.liveCount = h.budget.liveCount + nestedVecOuterCount before.length +
      tierCBlockCount (nestedVecChildRequests (before ++ [value])) := by dsimp only [cb]; omega
  have hclk : cb.liveCost = h.budget.liveCost + nestedVecOuterCost before.length +
      tierCBlockCost (nestedVecChildRequests (before ++ [value])) := by dsimp only [cb]; omega
  have hchildC : cb.peakCount ≤ tierCPeakCount h n := by
    have hr : b.liveCount + 4 ≤ h.budget.liveCount + tierCAddedCount n := by
      unfold tierCAddedCount
      omega
    unfold cb
    unfold tierCPeakCount at hbhi ⊢
    omega
  have hchildK : cb.peakCost ≤ tierCPeakCost h n := by
    have hr : b.liveCost + 4 * max (heapMaxRequest value.length) MallocngMinBlockCost ≤
        h.budget.liveCost + tierCAddedCost n := by
      unfold tierCAddedCost tierCAddedCount tierCMaxRequest heapMaxRequest MallocngMinBlockCost at *
      omega
    unfold cb
    unfold tierCPeakCost at hbkhi ⊢
    omega
  have hnextC : next.peakCount ≤ tierCPeakCount h n := by
    by_cases hz : before.length = 0
    · simp only [next, nestedVecPushBudget, hz, tierCVecCapacity, Nat.lt_irrefl, ↓reduceIte,
        mallocngAllocBudget]
      apply Nat.max_le.mpr ⟨hchildC, ?_⟩
      apply Nat.le_trans (m := h.budget.liveCount + tierCAddedCount n) ?_ (Nat.le_max_right _ _)
      unfold tierCAddedCount
      omega
    · have hcp : tierCVecCapacity 4 0 before.length ≠ 0 := by omega
      by_cases hf : before.length < tierCVecCapacity 4 0 before.length
      · simpa only [next, nestedVecPushBudget, hf, ↓reduceIte] using hchildC
      · simp only [next, nestedVecPushBudget, hf, hcp, ↓reduceIte, mallocngReallocBudget]
        apply Nat.max_le.mpr ⟨hchildC, ?_⟩
        apply Nat.le_trans (m := h.budget.liveCount + tierCAddedCount n) ?_ (Nat.le_max_right _ _)
        unfold tierCAddedCount
        omega
  have hnextK : next.peakCost ≤ tierCPeakCost h n := by
    by_cases hz : before.length = 0
    · simp only [next, nestedVecPushBudget, hz, tierCVecCapacity, Nat.lt_irrefl, ↓reduceIte,
        mallocngAllocBudget]
      apply Nat.max_le.mpr ⟨hchildK, ?_⟩
      apply Nat.le_trans (m := h.budget.liveCost + tierCAddedCost n) ?_ (Nat.le_max_right _ _)
      unfold nestedVecOuterCost at hclk
      simp only [hz, ↓reduceIte] at hclk
      unfold tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost at *
      omega
    · have hcp : tierCVecCapacity 4 0 before.length ≠ 0 := by omega
      by_cases hf : before.length < tierCVecCapacity 4 0 before.length
      · simpa only [next, nestedVecPushBudget, hf, ↓reduceIte] using hchildK
      · have he : tierCVecCapacity 4 0 before.length = before.length := by omega
        simp only [next, nestedVecPushBudget, hf, hcp, ↓reduceIte, mallocngReallocBudget]
        apply Nat.max_le.mpr ⟨hchildK, ?_⟩
        apply Nat.le_trans (m := h.budget.liveCost + tierCAddedCost n) ?_ (Nat.le_max_right _ _)
        unfold nestedVecOuterCost at hclk
        simp only [hz, ↓reduceIte, he] at hclk
        unfold tierCAddedCost tierCAddedCount tierCMaxRequest MallocngMinBlockCost at *
        omega
  dsimp only [cb] at hp hclc hclk
  unfold NestedVecBudgetState
  rw [hlen]
  exact ⟨by omega,
    by omega,
    Nat.le_trans hblo (Nat.le_trans hc.2.2.1 hp.2.2.1), hnextC,
    Nat.le_trans hbklo (Nat.le_trans hc.2.2.2 hp.2.2.2), hnextK⟩

end CaseStudies.AlloyRlp.Proofs
