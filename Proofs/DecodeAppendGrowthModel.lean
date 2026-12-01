module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

def appendPushCapacity (capacity length : Nat) : Nat :=
  if length < capacity then capacity else max (2 * capacity) 4

def appendPushBudget (capacity length : Nat) (b : MallocngBudget) : MallocngBudget :=
  if length < capacity then b else appendGrowthBudget capacity [] b

def appendCapacityAfter (capacity length : Nat) : Nat → Nat
  | 0 => capacity
  | count + 1 => appendCapacityAfter (appendPushCapacity capacity length) (length + 1) count

def appendBudgetAfter (capacity length : Nat) (b : MallocngBudget) : Nat → MallocngBudget
  | 0 => b
  | count + 1 => appendBudgetAfter (appendPushCapacity capacity length) (length + 1)
      (appendPushBudget capacity length b) count

theorem appendGrowthBudget_payload (capacity : Nat) (payload : List UInt8) (b : MallocngBudget) :
    appendGrowthBudget capacity payload b = appendGrowthBudget capacity [] b := by
  unfold appendGrowthBudget
  split
  · rfl
  · rfl

/-- Restarting the reviewed capacity recurrence at any intermediate capacity
preserves all later capacities. -/
theorem tierCVecCapacity_restart (minimum capacity start count : Nat) (hm : 0 < minimum) :
    tierCVecCapacity minimum (tierCVecCapacity minimum capacity start) (start + count) =
      tierCVecCapacity minimum capacity (start + count) := by
  induction count with
  | zero =>
    simp only [Nat.add_zero]
    exact tierCVecCapacity_of_le minimum _ start (tierCVecCapacity_room minimum capacity start hm)
  | succ count ih =>
    exact congrArg (fun c => if start + count < c then c else max minimum (2 * c)) ih

/-- Iterating the actual push capacity update equals the reviewed absolute
initialized-length recurrence, including an arbitrary entry reservation. -/
theorem appendCapacityAfter_spec (capacity length count : Nat) (hr : length ≤ capacity) :
    appendCapacityAfter capacity length count = tierCVecCapacity 4 capacity (length + count) := by
  induction count generalizing capacity length with
  | zero => simp only [appendCapacityAfter, Nat.add_zero]; exact (tierCVecCapacity_of_le 4 capacity length hr).symm
  | succ count ih =>
    have hn : length + 1 ≤ appendPushCapacity capacity length := by
      unfold appendPushCapacity
      split <;> omega
    rw [appendCapacityAfter, ih _ _ hn]
    have he : appendPushCapacity capacity length = tierCVecCapacity 4 capacity (length + 1) := by
      rw [tierCVecCapacity, tierCVecCapacity_of_le 4 capacity length hr]
      unfold appendPushCapacity
      split <;> simp_all [Nat.max_comm]
    rw [he]
    have hh := tierCVecCapacity_restart 4 capacity (length + 1) count (by decide)
    have hsum : length + (count + 1) = length + 1 + count := by omega
    rw [hsum]
    exact hh

theorem appendPushCapacity_room (capacity length : Nat) (hr : length ≤ capacity) :
    length + 1 ≤ appendPushCapacity capacity length := by
  unfold appendPushCapacity
  split <;> omega

theorem appendPushCapacity_bound (capacity length remaining bound : Nat)
    (hc : capacity ≤ bound) (ht : 2 * (length + remaining) + 4 ≤ bound) (hn : 0 < remaining) :
    appendPushCapacity capacity length ≤ bound := by
  unfold appendPushCapacity
  split <;> omega

theorem appendPushBudget_peak (capacity length : Nat) (b : MallocngBudget) :
    b.peakCount ≤ (appendPushBudget capacity length b).peakCount ∧
    b.peakCost ≤ (appendPushBudget capacity length b).peakCost := by
  unfold appendPushBudget appendGrowthBudget mallocngAllocBudget mallocngReallocBudget
  split
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · split <;> exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

/-- A wire-length potential covers the extra live block in every call's
historical peak; a successful child consumes at least one byte. -/
theorem appendPushBudget_count_bound (capacity length remaining consumed bound : Nat)
    (b : MallocngBudget) (hp : b.peakCount ≤ bound)
    (hl : b.liveCount + remaining + 1 ≤ bound) (hc : 0 < consumed ∧ consumed ≤ remaining) :
    (appendPushBudget capacity length b).peakCount ≤ bound ∧
    (appendPushBudget capacity length b).liveCount + (remaining - consumed) + 1 ≤ bound := by
  unfold appendPushBudget appendGrowthBudget mallocngAllocBudget mallocngReallocBudget
  split
  · exact ⟨hp, by omega⟩
  · split <;> simp only [ite_true, Nat.max_le] <;> omega

/-- A vector owns at most one block. The potential of two for a zero-capacity
vector covers its first malloc followed by every overlapping realloc. -/
theorem appendPushBudget_live_bound (capacity length bound : Nat) (b : MallocngBudget)
    (hp : b.peakCount ≤ bound)
    (hl : b.liveCount + (if capacity = 0 then 2 else 1) ≤ bound) :
    (appendPushBudget capacity length b).peakCount ≤ bound ∧
    (appendPushBudget capacity length b).liveCount +
      (if appendPushCapacity capacity length = 0 then 2 else 1) ≤ bound := by
  by_cases hr : length < capacity
  · simpa only [appendPushBudget, appendPushCapacity, hr, ↓reduceIte] using And.intro hp hl
  · have hn : max (2 * capacity) 4 ≠ 0 := by omega
    simp only [appendPushBudget, appendPushCapacity, hr, ↓reduceIte, hn, appendGrowthBudget]
    by_cases hz : capacity = 0
    · simp only [hz, ↓reduceIte, mallocngAllocBudget, Nat.max_le] at *
      omega
    · simp only [hz, ↓reduceIte, mallocngReallocBudget, Nat.max_le] at *
      omega

end CaseStudies.AlloyRlp.Proofs
