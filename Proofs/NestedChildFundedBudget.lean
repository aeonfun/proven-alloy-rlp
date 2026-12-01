module
public import CaseStudies.AlloyRlp.Proofs.NestedChildBudget
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeBudgetStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Each real child push preserves the one-child live and historical budget.
The base budget may already contain any previously decoded outer/child vectors. -/
theorem nestedChild_budget_step (h : HeapContext) (limit capacity : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget)
    (hr : bs.length ≤ capacity) (hs : capacity ≤ 2 * bs.length + 8)
    (ht : bs.length + 1 ≤ limit)
    (hb : HeapBudgetPost h limit capacity b) (hz : capacity = 0 → b = h.budget) :
    HeapBudgetPost h limit (nestedChildNextCapacity capacity bs.length)
      (nestedChildNextBudget capacity bs b) := by
  have hrequest : max (2 * capacity) 8 ≤ heapMaxRequest limit := by unfold heapMaxRequest; omega
  by_cases hroom : bs.length < capacity
  · simpa only [nestedChildNextCapacity, nestedChildNextBudget, hroom, ↓reduceIte] using hb
  · have he : bs.length = capacity := by omega
    simp only [nestedChildNextCapacity, nestedChildNextBudget, hroom, ↓reduceIte]
    unfold nestedChildGrowBudget
    by_cases he0 : capacity = 0
    · simp only [he0, ↓reduceIte, Nat.mul_zero, Nat.zero_max, hz he0]
      exact heapBudgetPost_alloc h limit 8 (by decide) (by unfold heapMaxRequest; omega)
    · simp only [he0, ↓reduceIte]
      exact heapBudgetPost_realloc h limit capacity (max (2 * capacity) 8) bs b
        (by omega) (by omega) (by unfold heapMaxRequest; omega) hrequest hb

/-- The reviewed global nested budget funds every intermediate allocation
of the next child, including its transient old and new realloc buffers. -/
theorem nestedVec_child_funding (h : HeapContext) (n : Nat)
    (before : List (List UInt8)) (limit : Nat) (b : MallocngBudget)
    (hb : NestedVecBudgetState h n before b)
    (hsize : before.length + (before.map List.length).sum + 1 + limit ≤ n) :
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
