module

public import CaseStudies.AlloyRlp.Proofs.NestedVecCopiedFreeLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Repeated real child frees release exactly the nonzero requests; historical
peaks remain unchanged, including when an empty child skips the call. -/
theorem nestedInputFreeBudget_fields (values : List (List UInt8)) (b : MallocngBudget) :
    let after := nestedInputFreeBudget values b
    after.liveCount = b.liveCount - tierCBlockCount (values.map List.length) ∧
    after.liveCost = b.liveCost - tierCBlockCost (values.map List.length) ∧
    after.peakCount = b.peakCount ∧ after.peakCost = b.peakCost := by
  induction values generalizing b with
  | nil => simp [nestedInputFreeBudget, tierCBlockCount, tierCBlockCost]
  | cons v vs ih =>
    have ht := ih (nestedInputNextFreeBudget v b)
    by_cases he : v = []
    · simpa [nestedInputFreeBudget, nestedInputNextFreeBudget, he] using ht
    · have hn : v.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr he)
      simp only [nestedInputFreeBudget, List.map_cons, tierCBlockCount_cons, tierCBlockCost_cons,
        hn, ↓reduceIte, nestedInputNextFreeBudget, he, mallocngFreeBudget, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      omega

/-- The child-copy loop followed by its cleanup restores the exact live
budget while retaining the historical peaks actually reached by allocation. -/
theorem nestedInputBudget_released (values : List (List UInt8)) (b : MallocngBudget) :
    let allocated := nestedInputBudget values b
    let released := nestedInputFreeBudget values allocated
    released.liveCount = b.liveCount ∧ released.liveCost = b.liveCost ∧
    released.peakCount = allocated.peakCount ∧ released.peakCost = allocated.peakCost := by
  have ha := nestedInputBudget_fields values b
  have hf := nestedInputFreeBudget_fields values (nestedInputBudget values b)
  dsimp only at ha hf ⊢
  omega

theorem tierCBlockCost_bound (requests : List Nat) :
    tierCBlockCost requests ≤ requests.length * VerifiedLibraries.Mallocng.MallocngMinBlockCost +
      requests.sum := by
  induction requests with
  | nil => simp [tierCBlockCost]
  | cons n ns ih =>
    simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost] at ih ⊢
    simp only [tierCBlockCost_cons, List.length_cons, List.sum_cons,
      VerifiedLibraries.Mallocng.MallocngMinBlockCost]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; omega
    · simp only [hn, ↓reduceIte]
      have hm : max n 65536 ≤ n + 65536 := by omega
      omega

theorem tierCBlockCount_bound (requests : List Nat) : tierCBlockCount requests ≤ requests.length := by
  unfold tierCBlockCount
  exact List.length_filter_le _ _

/-- Actual allocation and release order for every helper-created temporary,
including the outer descriptor buffer. The empty helper creates no blocks. -/
def nestedInputReleasedBudget (values : List (List UInt8)) (b : MallocngBudget) : MallocngBudget :=
  if values = [] then b else
    mallocngFreeBudget false (24 * values.length)
      (nestedInputFreeBudget values
        (nestedInputBudget values (mallocngAllocBudget true (24 * values.length) b)))

/-- All live child and outer allocations are released; peak accounting fits
the unchanged reviewed Tier C postcondition for every nested borrowed input. -/
theorem nestedInput_released_reviewed_budget (h : HeapContext) (values : List (List UInt8)) :
    TierCHeapBudgetPost h (tierCNestedSize values) [] [] (nestedInputReleasedBudget values h.budget) := by
  by_cases he : values = []
  · simp only [nestedInputReleasedBudget, he, ↓reduceIte]
    exact tierCHeapBudgetPost_unchanged h _
  · have ha := nestedInputBudget_fields values (mallocngAllocBudget true (24 * values.length) h.budget)
    have hr := nestedInputBudget_released values (mallocngAllocBudget true (24 * values.length) h.budget)
    have hc := tierCBlockCost_bound (values.map List.length)
    have hn := tierCBlockCount_bound (values.map List.length)
    simp only [List.length_map] at hc hn
    simp only [mallocngAllocBudget, ↓reduceIte] at ha hr
    simp only [nestedInputReleasedBudget, he, ↓reduceIte, TierCHeapBudgetPost,
      tierCBlockCount, tierCBlockCost, List.filter_nil, List.length_nil, List.map_nil, List.sum_nil,
      mallocngFreeBudget, Bool.false_eq_true, Nat.sub_zero, Nat.add_zero,
      Nat.zero_le, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest tierCNestedSize
    simp only [mallocngAllocBudget, ↓reduceIte, VerifiedLibraries.Mallocng.MallocngMinBlockCost] at *
    omega

end CaseStudies.AlloyRlp.Proofs
