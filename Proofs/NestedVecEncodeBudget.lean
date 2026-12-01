module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Exact allocation/free order: outer descriptors, nonempty child copies,
output bytes, child frees, then outer free. Empty input creates only output. -/
def nestedEncodeBudget (values : List (List UInt8)) (size : Nat)
    (b : MallocngBudget) : MallocngBudget :=
  if values = [] then mallocngAllocBudget true size b else
    mallocngFreeBudget false (24 * values.length)
      (nestedInputFreeBudget values
        (mallocngAllocBudget true size
          (nestedInputBudget values (mallocngAllocBudget true (24 * values.length) b))))

/-- All actual nested encoder requests together fit the unchanged resource
envelope. Bounds concern arbitrary values and follow from reviewed resources. -/
theorem nestedEncode_sizes (values : List (List UInt8))
    (hchildren : ∀ bs ∈ values, 2 * bs.length < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values < 2^63) :
    0 < headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values ∧
      24 * values.length + (values.map List.length).sum +
        headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values ≤
        tierCMaxRequest (tierCNestedSize values) := by
  have hp := nestedListPayloadLength_bound values hchildren
  have hn : (BitVec.ofNat 64 (nestedListPayloadLength values)).toNat = nestedListPayloadLength values := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hh := headerLength_bounds true (BitVec.ofNat 64 (nestedListPayloadLength values))
  rw [hn] at hh
  unfold tierCMaxRequest tierCNestedSize
  omega

/-- Every temporary copy is released, the exact output stays live, and all
historical peaks fit every clause of the existing reviewed budget post. -/
theorem nestedEncode_reviewed_budget (h : HeapContext) (values : List (List UInt8)) (size : Nat)
    (hpos : 0 < size)
    (hsum : 24 * values.length + (values.map List.length).sum + size ≤
      tierCMaxRequest (tierCNestedSize values)) :
    TierCHeapBudgetPost h (tierCNestedSize values) [] [size]
      (nestedEncodeBudget values size h.budget) := by
  have hnz : size ≠ 0 := by omega
  have hc : tierCBlockCount [size] = 1 := by simp [tierCBlockCount, hnz]
  have hk : tierCBlockCost [size] = max size VerifiedLibraries.Mallocng.MallocngMinBlockCost := by simp [tierCBlockCost, hnz]
  by_cases he : values = []
  · subst values
    simp only [nestedEncodeBudget, ↓reduceIte]
    simp only [TierCHeapBudgetPost, hc, hk,
      show tierCBlockCount [] = 0 from rfl, show tierCBlockCost [] = 0 from rfl,
      List.filter_nil, List.length_nil, List.map_nil, List.sum_nil,
      List.filter_cons, bne_iff_ne, hnz, ↓reduceIte, List.length_cons, List.map_cons,
      List.sum_cons, Nat.add_zero, Nat.zero_le, Nat.sub_zero, true_and,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      mallocngAllocBudget]
    unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest tierCNestedSize at *
    simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost, List.length_nil, List.map_nil, List.sum_nil] at *
    omega
  · have ha := nestedInputBudget_fields values (mallocngAllocBudget true (24 * values.length) h.budget)
    have hf := nestedInputFreeBudget_fields values
      (mallocngAllocBudget true size
        (nestedInputBudget values (mallocngAllocBudget true (24 * values.length) h.budget)))
    have hcount := tierCBlockCount_bound (values.map List.length)
    have hcost := tierCBlockCost_bound (values.map List.length)
    simp only [List.length_map] at hcount hcost
    simp only [mallocngAllocBudget, ↓reduceIte] at ha hf
    simp only [nestedEncodeBudget, he, ↓reduceIte, TierCHeapBudgetPost, hc, hk,
      show tierCBlockCount [] = 0 from rfl, show tierCBlockCost [] = 0 from rfl,
      List.filter_nil, List.length_nil, List.map_nil, List.sum_nil,
      List.filter_cons, bne_iff_ne, hnz, ↓reduceIte, List.length_cons, List.map_cons,
      List.sum_cons, Nat.add_zero, Nat.zero_le, Nat.sub_zero, true_and,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      mallocngFreeBudget, mallocngAllocBudget, Bool.false_eq_true]
    unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest tierCNestedSize at *
    simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost] at *
    omega

end CaseStudies.AlloyRlp.Proofs
