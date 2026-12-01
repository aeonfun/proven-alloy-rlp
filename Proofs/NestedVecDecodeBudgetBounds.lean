module

public import CaseStudies.AlloyRlp.Proofs.NestedVecRunBudgetLive
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Only nonempty children allocate. Their exact capacities and charged
costs are bounded by the decoded integer count, not the number of iterations. -/
theorem nestedVecChildRequests_bounds (values : List (List UInt8)) :
    let requests := nestedVecChildRequests values
    let size := (values.map List.length).sum
    tierCBlockCount requests ≤ values.length ∧ tierCBlockCount requests ≤ size ∧
    requests.sum ≤ 2 * size + 8 * tierCBlockCount requests ∧
    tierCBlockCost requests ≤ tierCBlockCount requests * MallocngMinBlockCost + requests.sum := by
  induction values with
  | nil => simp [nestedVecChildRequests, tierCBlockCount, tierCBlockCost]
  | cons value rest ih =>
    have hc := tierCVecCapacity_fresh_bounds 8 (by decide) value.length
    dsimp only at ih ⊢
    simp only [nestedVecChildRequests, List.map_cons, List.length_cons, List.sum_cons,
      tierCBlockCount_cons, tierCBlockCost_cons] at ih ⊢
    by_cases hz : tierCVecCapacity 8 0 value.length = 0
    · have hv : value.length = 0 := by omega
      simp only [hz, hv, tierCVecCapacity, ↓reduceIte, Nat.zero_add, Nat.mul_zero] at *
      omega
    · have hv : 0 < value.length := by
        by_cases he : value.length = 0
        · simp [he, tierCVecCapacity] at hz
        · omega
      simp only [hz, ↓reduceIte, MallocngMinBlockCost] at *
      omega

@[simp] theorem nestedVecChildRequests_append (before after : List (List UInt8)) :
    nestedVecChildRequests (before ++ after) = nestedVecChildRequests before ++ nestedVecChildRequests after := by
  simp [nestedVecChildRequests]

@[simp] theorem tierCBlockCount_append (before after : List Nat) :
    tierCBlockCount (before ++ after) = tierCBlockCount before + tierCBlockCount after := by
  simp [tierCBlockCount]

@[simp] theorem tierCBlockCost_append (before after : List Nat) :
    tierCBlockCost (before ++ after) = tierCBlockCost before + tierCBlockCost after := by
  simp [tierCBlockCost, List.filter_append, List.map_append, List.sum_append]

/-- The exact live output requests satisfy every reviewed count and request
bound directly from successful wire decoding, including arbitrary empties. -/
theorem nestedVecDecodedRequests_bounds (n : Nat) (values : List (List UInt8))
    (hsize : values.length + (values.map List.length).sum ≤ n) :
    let requests := 24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values
    tierCBlockCount requests ≤ tierCAddedCount n ∧ requests.sum ≤ tierCMaxRequest n ∧
      ∀ request ∈ requests, request ≤ tierCMaxRequest n := by
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have hb := nestedVecChildRequests_bounds values
  dsimp only at hb ⊢
  have ht : 2 * tierCBlockCount (nestedVecChildRequests values) ≤ n := by omega
  have hcount : tierCBlockCount (24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values) ≤
      tierCAddedCount n := by
    rw [tierCBlockCount_cons]
    unfold tierCAddedCount
    split <;> omega
  have hsum : (24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values).sum ≤ tierCMaxRequest n := by
    simp only [List.sum_cons]
    unfold tierCMaxRequest
    omega
  refine ⟨hcount, hsum, ?_⟩
  intro request hr
  have hmem : ∀ (rs : List Nat) (r : Nat), r ∈ rs → r ≤ rs.sum := by
    intro rs
    induction rs with
    | nil => intro r he; simp at he
    | cons x xs ih =>
      intro r he
      rcases List.mem_cons.mp he with rfl | he
      · simp only [List.sum_cons]; omega
      · have ht := ih r he
        simp only [List.sum_cons]; omega
  exact Nat.le_trans (hmem _ request hr) hsum

/-- Final child capacity metadata recovers the exact request list used by the
actual stock-free cleanup, independently of allocator-selected addresses. -/
theorem nestedVecChildRequests_metadata (children : List (List UInt8 × TierCAllocation))
    (hc : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length) :
    children.map (fun child => child.2.capacity) = nestedVecChildRequests (children.map Prod.fst) := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    have hh := hc child (by simp)
    have ht := ih (fun child hm => hc child (List.mem_cons_of_mem _ hm))
    simp only [nestedVecChildRequests, List.map_cons] at ht ⊢
    rw [hh, ht]

/-- On an error after any successful outer prefix, real capacity-sized frees
restore the exact entry live fields; all historical peaks remain recorded. -/
theorem nestedVecDecodedErrorBudget_live (h : HeapContext) (values : List (List UInt8))
    (children : List (List UInt8 × TierCAllocation)) (budget : MallocngBudget)
    (hv : children.map Prod.fst = values)
    (hc : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length)
    (hbudget : HeapBudgetPost { h with budget := nestedVecRunBudget 0 values h.budget } 0 0 budget) :
    let after := nestedDecodedErrorBudget (tierCVecCapacity 4 0 values.length) children budget
    after.liveCount = h.budget.liveCount ∧ after.liveCost = h.budget.liveCost ∧
      after.peakCount = budget.peakCount ∧ after.peakCost = budget.peakCost := by
  have hl := nestedVecRunBudget_fresh_live h values
  have he := nestedVecChildRequests_metadata children hc
  rw [hv] at he
  have hb := nestedDecodedErrorBudget_released (tierCVecCapacity 4 0 values.length) children h.budget budget
  apply hb
  · rw [he]
    have ht := hbudget.1
    simpa only [↓reduceIte, Nat.add_zero] using ht.trans hl.1
  · rw [he]
    have ht := hbudget.2.1
    simpa only [↓reduceIte, Nat.add_zero] using ht.trans hl.2.1

end CaseStudies.AlloyRlp.Proofs
