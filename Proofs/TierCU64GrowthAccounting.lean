module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowthModel
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotPotential
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLoopModel

/-! Geometric accounting for the same push/capacity recurrence used by the
machine proofs. These are request-history bounds, not a new allocator rule
or a smaller resource precondition for either decoder. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option autoImplicit false

/-- Every full-capacity push issues one request for the new word buffer.
The history can stop after any successful prefix, including before an error. -/
def appendGrowthRequests (capacity length : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 =>
    let next := appendPushCapacity capacity length
    let rest := appendGrowthRequests next (length + 1) count
    if length < capacity then rest else (8 * next) :: rest

/-- Geometric growth pays for every earlier buffer without charging a
constant per input item. Entry capacity is credited explicitly. -/
theorem appendGrowthRequests_sum (capacity length count : Nat) :
    (appendGrowthRequests capacity length count).sum + 16 * capacity ≤
      16 * appendCapacityAfter capacity length count := by
  induction count generalizing capacity length with
  | zero => simp [appendGrowthRequests, appendCapacityAfter]
  | succ count ih =>
    have hs := ih (appendPushCapacity capacity length) (length + 1)
    simp only [appendGrowthRequests, appendCapacityAfter]
    by_cases hf : length < capacity
    · simp only [hf, ↓reduceIte]
      simpa only [appendPushCapacity, hf, ↓reduceIte] using hs
    · simp only [hf, ↓reduceIte, List.sum_cons]
      have hg : 2 * capacity ≤ appendPushCapacity capacity length := by
        simp only [appendPushCapacity, hf, ↓reduceIte]
        omega
      omega

/-- Each allocation at least doubles the nonzero capacity potential. This
counts allocation events rather than pushes or borrowed wire bytes. -/
theorem appendGrowthRequests_power (capacity length count : Nat) :
    2 ^ (appendGrowthRequests capacity length count).length * max 1 capacity ≤
      max 1 (appendCapacityAfter capacity length count) := by
  induction count generalizing capacity length with
  | zero => simp [appendGrowthRequests, appendCapacityAfter]
  | succ count ih =>
    have hs := ih (appendPushCapacity capacity length) (length + 1)
    simp only [appendGrowthRequests, appendCapacityAfter]
    by_cases hf : length < capacity
    · simp only [hf, ↓reduceIte]
      simpa only [appendPushCapacity, hf, ↓reduceIte] using hs
    · simp only [hf, ↓reduceIte, List.length_cons, Nat.pow_succ, Nat.mul_assoc]
      have hd : 2 * max 1 capacity ≤ max 1 (appendPushCapacity capacity length) := by
        simp only [appendPushCapacity, hf, ↓reduceIte]
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left
        (2 ^ (appendGrowthRequests (appendPushCapacity capacity length) (length + 1) count).length) hd) hs

/-- The existing signed-byte-size guard bounds the number of real allocation
requests by 59, even for arbitrary entry reservations and partial prefixes. -/
theorem appendGrowthRequests_count (capacity length count : Nat)
    (hsize : 8 * appendCapacityAfter capacity length count < 2^63) :
    (appendGrowthRequests capacity length count).length ≤ 59 := by
  have hp := appendGrowthRequests_power capacity length count
  have hm := Nat.mul_le_mul_left (2 ^ (appendGrowthRequests capacity length count).length)
    (show 1 ≤ max 1 capacity by omega)
  simp only [Nat.mul_one] at hm
  by_cases hc : (appendGrowthRequests capacity length count).length ≤ 59
  · exact hc
  · have hge : 60 ≤ (appendGrowthRequests capacity length count).length := by omega
    have he := Nat.pow_le_pow_right (n := 2) (i := 60) (by decide) hge
    omega

/-- Accounting across any intermediate restart agrees with concatenating
histories. In particular, the same bounds apply to reached error prefixes. -/
theorem appendGrowthRequests_append (capacity length first rest : Nat) :
    appendGrowthRequests capacity length (first + rest) =
      appendGrowthRequests capacity length first ++
        appendGrowthRequests (appendCapacityAfter capacity length first) (length + first) rest := by
  induction first generalizing capacity length with
  | zero => simp [appendGrowthRequests, appendCapacityAfter]
  | succ first ih =>
    have ht : length + (first + 1) = (length + 1) + first := by omega
    simp only [Nat.succ_add, appendGrowthRequests, appendCapacityAfter, ih, ht]
    split <;> simp only [List.cons_append]

/-- The shared push recurrence keeps the historical live-block peak fixed,
even after arbitrarily many allocator calls. -/
theorem appendBudgetAfter_live_bound (capacity length count bound : Nat) (b : MallocngBudget)
    (hp : b.peakCount ≤ bound)
    (hl : b.liveCount + (if capacity = 0 then 2 else 1) ≤ bound) :
    (appendBudgetAfter capacity length b count).peakCount ≤ bound ∧
      (appendBudgetAfter capacity length b count).liveCount +
        (if appendCapacityAfter capacity length count = 0 then 2 else 1) ≤ bound := by
  induction count generalizing capacity length b with
  | zero => exact ⟨hp, hl⟩
  | succ count ih =>
    have hs := appendPushBudget_live_bound capacity length bound b hp hl
    exact ih (appendPushCapacity capacity length) (length + 1)
      (appendPushBudget capacity length b) hs.1 hs.2

/-- Byte contents do not affect the allocation log's ghost budget. -/
theorem appendPushBudget_tierCU64 (capacity length : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) :
    appendPushBudget capacity length b = tierCU64AppendNextBudget capacity length bytes b := by
  unfold appendPushBudget tierCU64AppendNextBudget appendGrowthBudget tierCU64GrowBudget
  split
  · rfl
  · split <;> rfl

/-- The fresh decoder's actual budget history uses this same recurrence. -/
theorem tierCU64AppendRunBudget_appendBudgetAfter (used : Nat) (bytes : List (BitVec 8))
    (values : List Nat) (b : MallocngBudget) :
    tierCU64AppendRunBudget used bytes values b =
      appendBudgetAfter (tierCVecCapacity 4 0 used) used b values.length := by
  induction values generalizing used bytes b with
  | nil => rfl
  | cons value rest ih =>
    have hc : appendPushCapacity (tierCVecCapacity 4 0 used) used =
        tierCVecCapacity 4 0 (used + 1) := tierCU64AppendNextCapacity_reviewed used
    simp only [tierCU64AppendRunBudget, List.length_cons, appendBudgetAfter, ih, hc]
    rw [appendPushBudget_tierCU64 _ _ bytes b]

/-- A fresh u64 decoder keeps only its single vector plus a realloc
transient, independently of the wire length and number of pushes. -/
theorem tierCU64AppendRunBudget_fixed_count (h : HeapContext) (values : List Nat) :
    (tierCU64AppendRunBudget 0 [] values h.budget).peakCount ≤
      max h.budget.peakCount (h.budget.liveCount + 2) := by
  rw [tierCU64AppendRunBudget_appendBudgetAfter]
  exact (appendBudgetAfter_live_bound 0 0 values.length _ h.budget
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)).1

/-- Sum the already proved per-malloc debit over a request history. This is
only arithmetic; applying it to realloc still requires its own trace rule. -/
theorem mallocPhysicalCharges_sum (requests : List Nat) (peak : Nat) :
    (requests.map fun r => Raw.rawMallocPhysicalBound r peak).sum =
      requests.sum + requests.length * (2097152 + 2048 * peak) := by
  induction requests with
  | nil => simp
  | cons request rest ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons, Nat.add_mul]
    simp only [Nat.one_mul, Raw.rawMallocPhysicalBound]
    omega

/-- A finite metadata constant suffices for the whole geometric request
history once an execution rule supplies the per-call physical debit. -/
theorem appendGrowthRequests_charge_bound (capacity length count peak : Nat)
    (hsize : 8 * appendCapacityAfter capacity length count < 2^63) :
    ((appendGrowthRequests capacity length count).map
      fun r => Raw.rawMallocPhysicalBound r peak).sum + 16 * capacity ≤
      16 * appendCapacityAfter capacity length count + 123731968 + 120832 * peak := by
  rw [mallocPhysicalCharges_sum]
  have hs := appendGrowthRequests_sum capacity length count
  have hn := appendGrowthRequests_count capacity length count hsize
  have hm := Nat.mul_le_mul_right (2097152 + 2048 * peak) hn
  simp only [Nat.mul_add] at *
  omega

/-- Wire bytes bound the initialized prefix; existing reserved capacity is
credited separately. This gives slope 32 for the sum of successful requests
and their finite per-call metadata allowance, before the final step reserve. -/
theorem appendGrowthRequests_charge_linear (capacity length count wire peak : Nat)
    (hr : length ≤ capacity) (hn : length + count ≤ capacity + wire)
    (hsize : 8 * appendCapacityAfter capacity length count < 2^63) :
    ((appendGrowthRequests capacity length count).map
      fun r => Raw.rawMallocPhysicalBound r peak).sum ≤
      32 * wire + 16 * capacity + 123732032 + 120832 * peak := by
  have hs := appendGrowthRequests_charge_bound capacity length count peak hsize
  have hb := tierCVecCapacity_bound 4 capacity (length + count)
  have hc : appendCapacityAfter capacity length count ≤ 2 * (capacity + wire) + 4 := by
    rw [appendCapacityAfter_spec capacity length count hr]
    omega
  omega

end CaseStudies.AlloyRlp.Proofs
