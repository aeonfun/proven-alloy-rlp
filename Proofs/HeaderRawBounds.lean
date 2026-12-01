module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The two arrays contain the same number of 16-byte entries: first borrowed
slice descriptors, then the transferable ItemSpan output. -/
theorem raw_requests_bound (n count : Nat) (hc : count ≤ n) :
    2 * (16 * count) ≤ tierCMaxRequest n ∧
      2 * max (16 * count) MallocngMinBlockCost ≤ tierCAddedCost n := by
  unfold tierCMaxRequest tierCAddedCost tierCAddedCount MallocngMinBlockCost
  omega

theorem raw_request_fits (h : HeapContext) (n count : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) (hc : count ≤ n) :
    16 * count ≤ MallocngMaxAllocSize ∧ 16 * count < 2^63 ∧
      16 * count ≤ tierCMaxRequest n := by
  obtain ⟨hmax, _⟩ := hf
  unfold tierCMaxRequest MallocngMaxAllocSize at *
  omega

/-- The real descriptor request is checked directly, independently of the
unused input suffix and the generic nested-vector resource envelope. -/
theorem raw_exact_request_fits (h : HeapContext) (count : Nat) (s : State)
    (hf : TierCRawResourcesFit h count s) :
    16 * count ≤ MallocngMaxAllocSize ∧ 16 * count < 2^63 ∧
      16 * count ≤ tierCMaxRequest count := by
  have hmax := hf.1
  unfold MallocngMaxAllocSize at hmax
  unfold tierCMaxRequest MallocngMaxAllocSize
  omega

/-- The actual LSL/LSR capacity checks cannot take an overflow/panic branch
for the descriptor count obtained from a reviewed caller's input. -/
theorem raw_capacity_guards (h : HeapContext) (n count : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) (hc : count ≤ n) :
    count < 2^59 ∧
      (BitVec.ofNat 64 count >>> 60) = 0#64 ∧
      (BitVec.ofNat 64 count <<< 4) = BitVec.ofNat 64 (16 * count) ∧
      (BitVec.ofNat 64 (16 * count)).ule 0x7ffffffffffffff8#64 = true := by
  have hfit := (raw_request_fits h n count s hf hc).2.1
  have hcount : count < 2^59 := by omega
  refine ⟨hcount, ?_, ?_, ?_⟩ <;> bv_arith

/-- Every nonempty descriptor request exceeds seven bytes, so the wrapper's
System-allocator shim takes its real direct-malloc path. -/
theorem raw_allocation_fast_path (h : HeapContext) (n count : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) (hc : count ≤ n) (hpos : 0 < count) :
    BitVec.ofNat 64 count ≠ 0#64 ∧
      (7#64).ult (BitVec.ofNat 64 (16 * count)) = true := by
  have hfit := (raw_request_fits h n count s hf hc).2.1
  constructor <;> bv_arith

theorem raw_capacity_no_grow (count written : Nat) (hw : written < count) :
    written ≠ count ∧ 16 * written + 16 ≤ 16 * count := by omega

/-- If a validated remaining payload is nonempty, at least one pre-counted
item remains. Thus the second pass's next push fits its exact allocation. -/
theorem raw_remaining_capacity (fuel offset : Nat) (bytes : List UInt8)
    (done remaining all : List (Nat × Nat))
    (hs : rawItemSpans fuel offset bytes = .ok remaining)
    (hb : bytes ≠ []) (hall : all = done ++ remaining) :
    done.length < all.length ∧ done.length ≠ all.length ∧
      16 * done.length + 16 ≤ 16 * all.length := by
  have hpos : 0 < bytes.length := List.length_pos_iff.mpr hb
  have hsum := (spans_shape fuel offset bytes remaining hs).1
  have hne : remaining ≠ [] := by
    intro hz
    subst remaining
    simp at hsum
    omega
  have hcount : 0 < remaining.length := List.length_pos_iff.mpr hne
  subst all
  simp only [List.length_append]
  omega

theorem raw_cache_slot (written : Nat) (hw : written < 32) :
    16 * written + 16 ≤ 512 := by omega

/-- Closed-form resource accounting for the two successful exact allocations
followed by free of the temporary slice-descriptor array. This is a pure
budget lemma; execution of the three calls is a separate machine obligation. -/
theorem raw_budget_two_alloc_free (h : HeapContext) (n count : Nat)
    (hc : count ≤ n) (hpos : 0 < count) :
    TierCHeapBudgetPost h n [] [16 * count]
      (mallocngFreeBudget false (16 * count)
        (mallocngAllocBudget true (16 * count)
          (mallocngAllocBudget true (16 * count) h.budget))) := by
  have hcost := (raw_requests_bound n count hc).2
  have hsize : 16 * count ≤ tierCMaxRequest n := by
    have := (raw_requests_bound n count hc).1
    omega
  have hcount : 2 ≤ tierCAddedCount n := by unfold tierCAddedCount; omega
  have hreq : 16 * count ≠ 0 := by omega
  have hfilter : ([16 * count].filter (· != 0)) = [16 * count] := by simp [hreq]
  simp only [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost,
    mallocngFreeBudget, mallocngAllocBudget, Bool.false_eq_true, ↓reduceIte,
    hfilter, List.filter_nil,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_zero,
    Nat.zero_le, true_and, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, tierCPeakCount, tierCPeakCost]
  omega

end CaseStudies.AlloyRlp.Proofs.Raw
