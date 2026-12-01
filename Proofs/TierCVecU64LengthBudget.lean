module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Malloc followed by free restores every live count/cost while retaining
exactly the historical peak reached by the one temporary input copy. -/
theorem tierCVecU64_length_budget (h : HeapContext) (n : Nat) :
    TierCHeapBudgetPost h n [] []
      (mallocngFreeBudget false n (mallocngAllocBudget true n h.budget)) := by
  simp only [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost,
    List.filter_nil, List.length_nil, List.map_nil, List.sum_nil,
    mallocngFreeBudget, mallocngAllocBudget, Bool.false_eq_true,
    ↓reduceIte, Nat.add_sub_cancel,
    Nat.sub_zero, Nat.add_zero, Nat.zero_le, Nat.le_max_left, true_and]
  unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest
  simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost]
  simp only [List.not_mem_nil, false_implies, implies_true, and_true]
  constructor <;> omega

/-- The exact machine length computed above is the reviewed result length. -/
theorem tierCVecU64_length_result (values : List (BitVec 64)) :
    (encodeVecU64Result (values.map BitVec.toNat)).length =
      listLengthU64 (values.map BitVec.toNat) := rfl

/-- No extra request-size premise is needed at the reviewed boundary. -/
theorem tierCVecU64_length_request_bound (h : HeapContext) (n : Nat) (s : State)
    (hfit : TierCHeapResourcesFit h n s) : n ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  unfold tierCMaxRequest at hm
  omega

end CaseStudies.AlloyRlp.Proofs
