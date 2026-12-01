module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Items

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- Natural-number model of the actual RawVec<u8>::grow_one capacity choice.
This is a loop-proof helper, not an allocator contract or a wire spec. -/
def heapU8PushCapacity (length capacity : Nat) : Nat :=
  if length = capacity then max (2 * capacity) 8 else capacity

theorem heapU8PushCapacity_bounds (length capacity : Nat)
    (hlen : length ≤ capacity) (hcap : capacity ≤ 2 * length + 8) :
    length + 1 ≤ heapU8PushCapacity length capacity ∧
      heapU8PushCapacity length capacity ≤ 2 * (length + 1) + 8 := by
  unfold heapU8PushCapacity
  split
  · next he =>
    have hlarge := Nat.le_max_left (2 * capacity) 8
    have hsmall := Nat.le_max_right (2 * capacity) 8
    constructor
    · omega
    · exact Nat.max_le.mpr ⟨by omega, by omega⟩
  · constructor <;> omega

/-- The reviewed resource domain implies the arithmetic bound needed to
exclude usize/isize overflow in Vec's real growth routine. -/
theorem heap_resource_input_bound (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) : n < 2^59 := by
  have hm := hf.1
  unfold heapMaxRequest MallocngMaxAllocSize at hm
  omega

theorem heapU8PushCapacity_request (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (length capacity : Nat)
    (hlen : length ≤ capacity) (hcap : capacity ≤ 2 * length + 8)
    (hitem : length < n) :
    heapU8PushCapacity length capacity ≤ heapMaxRequest n ∧
      heapU8PushCapacity length capacity < 2^63 := by
  have hb := (heapU8PushCapacity_bounds length capacity hlen hcap).2
  have hn := heap_resource_input_bound h n s hf
  constructor
  · unfold heapMaxRequest
    omega
  · omega

end CaseStudies.AlloyRlp.Proofs
