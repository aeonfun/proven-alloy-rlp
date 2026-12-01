module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

theorem heap_request_cost (n request : Nat) (hr : request ≤ heapMaxRequest n) :
    max request MallocngMinBlockCost ≤ max (heapMaxRequest n) MallocngMinBlockCost :=
  Nat.max_le.mpr ⟨Nat.le_trans hr (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- Exact accounting for the first live Vec allocation, using the existing
stock mallocng budget function and unchanged reviewed peak envelope. -/
theorem heapBudgetPost_alloc (h : HeapContext) (n request : Nat)
    (hp : 0 < request) (hr : request ≤ heapMaxRequest n) :
    HeapBudgetPost h n request (mallocngAllocBudget true request h.budget) := by
  have hc := heap_request_cost n request hr
  have hne : request ≠ 0 := by omega
  unfold HeapBudgetPost mallocngAllocBudget heapPeakCost heapPeakCount
  simp only [hne, ↓reduceIte, true_and]
  refine ⟨Nat.le_max_left _ _, ?_, Nat.le_max_left _ _, ?_⟩
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩

/-- Reallocation can occur arbitrarily many times without accumulating
historical live blocks. Peak accounting covers the old and new buffers
simultaneously, exactly as mallocngReallocBudget specifies. -/
theorem heapBudgetPost_realloc (h : HeapContext) (n oldRequest request : Nat)
    (bytes : List (BitVec 8)) (before : MallocngBudget)
    (ho : 0 < oldRequest) (hp : 0 < request)
    (hor : oldRequest ≤ heapMaxRequest n) (hr : request ≤ heapMaxRequest n)
    (hb : HeapBudgetPost h n oldRequest before) :
    HeapBudgetPost h n request
      (mallocngReallocBudget true (some (oldRequest, bytes)) request before) := by
  have hco := heap_request_cost n oldRequest hor
  have hcn := heap_request_cost n request hr
  have hone : oldRequest ≠ 0 := by omega
  have hne : request ≠ 0 := by omega
  unfold HeapBudgetPost heapPeakCost heapPeakCount at hb ⊢
  simp only [hone, hne, ↓reduceIte] at hb ⊢
  unfold mallocngReallocBudget
  simp only [↓reduceIte]
  omega

/-- A partially initialized Vec is charged by its capacity, not its length.
Freeing it recovers the original live budget while retaining bounded peaks. -/
theorem heapBudgetPost_free (h : HeapContext) (n request : Nat)
    (before : MallocngBudget) (hp : 0 < request)
    (hb : HeapBudgetPost h n request before) :
    HeapBudgetPost h n 0 (mallocngFreeBudget false request before) := by
  have hne : request ≠ 0 := by omega
  unfold HeapBudgetPost heapPeakCost heapPeakCount at hb ⊢
  simp only [hne, ↓reduceIte, Nat.add_zero] at hb ⊢
  unfold mallocngFreeBudget
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

def heapU8GrowthBudget (before : MallocngBudget) (oldRequest : Nat) :
    List Nat → MallocngBudget
  | [] => before
  | request :: requests =>
    heapU8GrowthBudget
      (mallocngReallocBudget true (some (oldRequest, [])) request before) request requests

def heapU8LastRequest (oldRequest : Nat) : List Nat → Nat
  | [] => oldRequest
  | request :: requests => heapU8LastRequest request requests

/-- The same peak envelope works after any finite sequence of real realloc
budget transitions. No artificial bound on the number of growths is assumed. -/
theorem heapBudgetPost_growths (h : HeapContext) (n oldRequest : Nat)
    (before : MallocngBudget) (requests : List Nat)
    (ho : 0 < oldRequest) (hor : oldRequest ≤ heapMaxRequest n)
    (hb : HeapBudgetPost h n oldRequest before)
    (hr : ∀ request ∈ requests, 0 < request ∧ request ≤ heapMaxRequest n) :
    HeapBudgetPost h n (heapU8LastRequest oldRequest requests)
      (heapU8GrowthBudget before oldRequest requests) := by
  induction requests generalizing oldRequest before with
  | nil => exact hb
  | cons request requests ih =>
    have hp := hr request (by simp)
    exact ih request
      (mallocngReallocBudget true (some (oldRequest, [])) request before)
      hp.1 hp.2 (heapBudgetPost_realloc h n oldRequest request [] before ho hp.1 hor hp.2 hb)
      (by intro r hm; exact hr r (List.mem_cons_of_mem request hm))

theorem heapU8LastRequest_pos (oldRequest : Nat) (requests : List Nat)
    (ho : 0 < oldRequest) (hr : ∀ request ∈ requests, 0 < request) :
    0 < heapU8LastRequest oldRequest requests := by
  induction requests generalizing oldRequest with
  | nil => exact ho
  | cons request requests ih =>
    exact ih request (hr request (by simp))
      (by intro r hm; exact hr r (List.mem_cons_of_mem request hm))

/-- Cleanup after any number of allocations/growths, including failure after
some successful item pushes, leaves no extra live block in the accounting. -/
theorem heapBudgetPost_growths_free (h : HeapContext) (n request : Nat)
    (requests : List Nat) (hp : 0 < request) (hr : request ≤ heapMaxRequest n)
    (hrs : ∀ r ∈ requests, 0 < r ∧ r ≤ heapMaxRequest n) :
    HeapBudgetPost h n 0
      (mallocngFreeBudget false (heapU8LastRequest request requests)
        (heapU8GrowthBudget (mallocngAllocBudget true request h.budget) request requests)) := by
  apply heapBudgetPost_free
  · exact heapU8LastRequest_pos request requests hp (by intro r hm; exact (hrs r hm).1)
  · exact heapBudgetPost_growths h n request _ requests hp hr
      (heapBudgetPost_alloc h n request hp hr) hrs

end CaseStudies.AlloyRlp.Proofs
