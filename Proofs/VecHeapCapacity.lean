module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- The reviewed capacity recurrence remains an invariant over arbitrarily
many real pushes; the minimum is positive for all three vector layouts. -/
theorem tierCVecCapacity_fresh_bounds (minimum : Nat) (hm : 0 < minimum) (length : Nat) :
    length ≤ tierCVecCapacity minimum 0 length ∧
      tierCVecCapacity minimum 0 length ≤ 2 * length + minimum := by
  induction length with
  | zero => simp [tierCVecCapacity]
  | succ length ih =>
    simp only [tierCVecCapacity]
    split
    · constructor <;> omega
    · next hn =>
      have he : tierCVecCapacity minimum 0 length = length := by omega
      rw [he]
      have hl := Nat.le_max_left minimum (2 * length)
      have hr := Nat.le_max_right minimum (2 * length)
      constructor
      · omega
      · exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem tierCVecCapacity_fresh_step (minimum length : Nat) :
    tierCVecCapacity minimum 0 (length + 1) =
      if length = tierCVecCapacity minimum 0 length then
        max minimum (2 * tierCVecCapacity minimum 0 length)
      else tierCVecCapacity minimum 0 length := by
  by_cases hm : minimum = 0
  · subst minimum
    have hz : ∀ n, tierCVecCapacity 0 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [tierCVecCapacity, ih]
    simp [hz]
  · have hb := (tierCVecCapacity_fresh_bounds minimum (by omega) length).1
    simp only [tierCVecCapacity]
    split <;> split <;> omega

theorem tierC_resources_input_bound (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) : n < 2^57 := by
  have hb := hf.1
  unfold tierCMaxRequest MallocngMaxAllocSize at hb
  omega

/-- Width-eight storage uses at most the reviewed request bound. This bound
is derived from the number of decoded elements and carries no input filter. -/
theorem tierC_u64_capacity_request (n length : Nat) (hl : length ≤ n) :
    8 * tierCVecCapacity 4 0 length ≤ tierCMaxRequest n := by
  have hb := (tierCVecCapacity_fresh_bounds 4 (by decide) length).2
  unfold tierCMaxRequest
  omega

theorem tierC_nested_capacity_request (n length : Nat) (hl : length ≤ n) :
    24 * tierCVecCapacity 4 0 length ≤ tierCMaxRequest n := by
  have hb := (tierCVecCapacity_fresh_bounds 4 (by decide) length).2
  unfold tierCMaxRequest
  omega

/-- The raw u64 grow_one and the reviewed push recurrence choose the same
capacity when the current buffer is full. -/
theorem heapU64_grow_capacity_eq (length : Nat)
    (hfull : length = tierCVecCapacity 4 0 length) :
    tierCVecCapacity 4 0 (length + 1) =
      max (2 * tierCVecCapacity 4 0 length) 4 := by
  rw [tierCVecCapacity_fresh_step, ite_eq_left hfull, Nat.max_comm]

end CaseStudies.AlloyRlp.Proofs
