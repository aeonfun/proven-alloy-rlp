module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeBudgetStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact complete successful allocation history preserves every global
budget field, through arbitrary empty children and repeated reallocations. -/
theorem nestedVecRunBudget_state (h : HeapContext) (n : Nat)
    (before values : List (List UInt8)) (b : MallocngBudget)
    (hb : NestedVecBudgetState h n before b)
    (hsize : before.length + (before.map List.length).sum +
      values.length + (values.map List.length).sum ≤ n) :
    NestedVecBudgetState h n (before ++ values) (nestedVecRunBudget before.length values b) := by
  induction values generalizing before b with
  | nil => simpa only [List.append_nil, nestedVecRunBudget] using hb
  | cons value rest ih =>
    have hs := nestedVec_budget_step h n before value b hb (by
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hsize
      omega)
    have ht := ih (before ++ [value])
      (nestedVecPushBudget (tierCVecCapacity 4 0 before.length) before.length
        (nestedChildRunBudget 0 [] value b)) hs (by
          simp only [List.length_append, List.length_singleton, List.map_append,
            List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
            Nat.add_zero]
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hsize
          omega)
    simpa only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_singleton, nestedVecRunBudget] using ht

/-- Complete actual successful outer history satisfies every clause of the
unchanged reviewed Tier C budget post. The proof uses only decoded wire size;
no allocation success or memory-fit premise is introduced here. -/
theorem nestedVecRunBudget_reviewed_post (h : HeapContext) (n : Nat)
    (values : List (List UInt8))
    (hsize : values.length + (values.map List.length).sum ≤ n) :
    TierCHeapBudgetPost h n []
      (24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values)
      (nestedVecRunBudget 0 values h.budget) := by
  have hi : NestedVecBudgetState h n [] h.budget := by
    simp only [NestedVecBudgetState, nestedVecOuterCount, nestedVecOuterCost,
      List.length_nil, ↓reduceIte, nestedVecChildRequests, List.map_nil,
      tierCBlockCount, tierCBlockCost, List.filter_nil, List.length_nil,
      List.map_nil, List.sum_nil, Nat.add_zero, Nat.le_refl, true_and]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  have hs := nestedVecRunBudget_state h n [] values h.budget hi (by simpa using hsize)
  have hl := nestedVecRunBudget_fresh_live h values
  have hb := nestedVecDecodedRequests_bounds n values hsize
  simp only [List.nil_append, List.length_nil] at hs
  rcases hs with ⟨_, _, hpclo, hpchi, hpklo, hpkhi⟩
  simp only [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, List.filter_nil,
    List.length_nil, List.map_nil, List.sum_nil, Nat.zero_le, Nat.sub_zero, true_and]
  exact ⟨hl.1, hl.2.1, hpclo, hpchi, hpklo, hpkhi, hb.1, hb.2.1, hb.2.2⟩

/-- Direct bridge from the independent reviewed successful item parser. -/
theorem nestedVec_decode_budget (h : HeapContext) (fuel : Nat) (bytes : List UInt8)
    (values : List (List UInt8)) (ho : decodeVecU8Items fuel bytes = .ok values) :
    TierCHeapBudgetPost h bytes.length []
      (24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values)
      (nestedVecRunBudget 0 values h.budget) :=
  nestedVecRunBudget_reviewed_post h bytes.length values (nestedVec_items_size fuel bytes values ho)

end CaseStudies.AlloyRlp.Proofs
