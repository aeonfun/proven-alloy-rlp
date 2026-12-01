module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodedFreeBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Capacity requests of successfully decoded child vectors, including zeros. -/
def nestedVecChildRequests (values : List (List UInt8)) : List Nat :=
  values.map (fun v => tierCVecCapacity 8 0 v.length)

def nestedVecOuterCount (used : Nat) : Nat := if used = 0 then 0 else 1

def nestedVecOuterCost (used : Nat) : Nat :=
  if used = 0 then 0 else max (24 * tierCVecCapacity 4 0 used) MallocngMinBlockCost

/-- The complete child growth history has exact final live fields. The
historical peaks are monotone; realloc does not create fictitious live blocks. -/
theorem nestedChildRunBudget_live (h : HeapContext) (values : List UInt8) (b : MallocngBudget) :
    let capacity := tierCVecCapacity 8 0 values.length
    let after := nestedChildRunBudget 0 [] values b
    after.liveCount = b.liveCount + (if capacity = 0 then 0 else 1) ∧
    after.liveCost = b.liveCost + (if capacity = 0 then 0 else max capacity MallocngMinBlockCost) ∧
    b.peakCount ≤ after.peakCount ∧ b.peakCost ≤ after.peakCost := by
  have ht := nestedChildRunBudget_post { h with budget := b } values.length 0 [] values b
    (by simp) (by simp) (by simp)
    (by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega) (by simp)
  have hc : nestedChildRunCapacity 0 0 values.length = tierCVecCapacity 8 0 values.length := by
    simpa only [tierCVecCapacity, Nat.zero_add] using nestedChildRunCapacity_reviewed 0 values.length
  simp only [List.length_nil, HeapBudgetPost, hc] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2.1⟩

/-- Exact outer live-budget replacement at one actual insertion. -/
theorem nestedVecPushBudget_live (used : Nat) (b : MallocngBudget)
    (hcount : nestedVecOuterCount used ≤ b.liveCount)
    (hcost : nestedVecOuterCost used ≤ b.liveCost) :
    let after := nestedVecPushBudget (tierCVecCapacity 4 0 used) used b
    after.liveCount + nestedVecOuterCount used = b.liveCount + nestedVecOuterCount (used + 1) ∧
    after.liveCost + nestedVecOuterCost used = b.liveCost + nestedVecOuterCost (used + 1) ∧
    b.peakCount ≤ after.peakCount ∧ b.peakCost ≤ after.peakCost := by
  have hb := tierCVecCapacity_fresh_bounds 4 (by decide) used
  by_cases hz : used = 0
  · subst used
    simp [nestedVecPushBudget, tierCVecCapacity, nestedVecOuterCount, nestedVecOuterCost,
      mallocngAllocBudget, Nat.le_max_left]
  · have hcap : tierCVecCapacity 4 0 used ≠ 0 := by omega
    have hnz : used + 1 ≠ 0 := by omega
    by_cases hf : used < tierCVecCapacity 4 0 used
    · have he : tierCVecCapacity 4 0 (used + 1) = tierCVecCapacity 4 0 used := by
        simp only [tierCVecCapacity, hf, ↓reduceIte]
      simp only [nestedVecPushBudget, hf, ↓reduceIte, nestedVecOuterCount,
        nestedVecOuterCost, hz, hnz, he, Nat.le_refl, and_self]
    · have he : used = tierCVecCapacity 4 0 used := by omega
      have hn : tierCVecCapacity 4 0 (used + 1) = max (2 * tierCVecCapacity 4 0 used) 4 := by
        rw [tierCVecCapacity_fresh_step, ite_eq_left he, Nat.max_comm]
      simp only [nestedVecPushBudget, hf, hcap, ↓reduceIte, mallocngReallocBudget,
        nestedVecOuterCount, nestedVecOuterCost, hz, hnz, hn] at hcount hcost ⊢
      refine ⟨trivial, ?_, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      rw [Nat.add_right_comm, Nat.sub_add_cancel hcost]

/-- Exact complete live accounting across any number of successful children,
starting with any budget containing the current outer allocation. -/
theorem nestedVecRunBudget_live (h : HeapContext) (used : Nat)
    (values : List (List UInt8)) (b : MallocngBudget)
    (hcount : nestedVecOuterCount used ≤ b.liveCount)
    (hcost : nestedVecOuterCost used ≤ b.liveCost) :
    let after := nestedVecRunBudget used values b
    let requests := nestedVecChildRequests values
    after.liveCount + nestedVecOuterCount used = b.liveCount +
      nestedVecOuterCount (used + values.length) + tierCBlockCount requests ∧
    after.liveCost + nestedVecOuterCost used = b.liveCost +
      nestedVecOuterCost (used + values.length) + tierCBlockCost requests ∧
    b.peakCount ≤ after.peakCount ∧ b.peakCost ≤ after.peakCost := by
  induction values generalizing used b with
  | nil => simp [nestedVecRunBudget, nestedVecChildRequests, tierCBlockCount, tierCBlockCost]
  | cons value rest ih =>
    have hc := nestedChildRunBudget_live h value b
    dsimp only at hc
    have hp := nestedVecPushBudget_live used (nestedChildRunBudget 0 [] value b)
      (by omega) (by omega)
    dsimp only at hp
    have ht := ih (used + 1)
      (nestedVecPushBudget (tierCVecCapacity 4 0 used) used (nestedChildRunBudget 0 [] value b))
      (by omega) (by omega)
    dsimp only at ht
    simp only [nestedVecChildRequests] at ht
    simp only [nestedVecRunBudget, nestedVecChildRequests, List.map_cons,
      tierCBlockCount_cons, tierCBlockCost_cons, List.length_cons]
    have he : used + 1 + rest.length = used + (rest.length + 1) := by omega
    rw [he] at ht
    omega

/-- The successful history leaves precisely the reviewed outer and child
capacity requests live, while preserving every unrelated entry allocation. -/
theorem nestedVecRunBudget_fresh_live (h : HeapContext) (values : List (List UInt8)) :
    let after := nestedVecRunBudget 0 values h.budget
    let requests := 24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values
    after.liveCount = h.budget.liveCount + tierCBlockCount requests ∧
    after.liveCost = h.budget.liveCost + tierCBlockCost requests ∧
    h.budget.peakCount ≤ after.peakCount ∧ h.budget.peakCost ≤ after.peakCost := by
  have ht := nestedVecRunBudget_live h 0 values h.budget (by simp [nestedVecOuterCount])
    (by simp [nestedVecOuterCost])
  have hb := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have he : 24 * tierCVecCapacity 4 0 values.length = 0 ↔ values.length = 0 := by
    constructor
    · intro hz; omega
    · intro hz; simp [hz, tierCVecCapacity]
  dsimp only at ht ⊢
  simp only [nestedVecOuterCount, nestedVecOuterCost, Nat.zero_add, Nat.add_zero,
    tierCBlockCount_cons, tierCBlockCost_cons, he, ↓reduceIte] at ht ⊢
  omega

end CaseStudies.AlloyRlp.Proofs
