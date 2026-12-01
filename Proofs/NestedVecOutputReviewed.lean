module

public import CaseStudies.AlloyRlp.Proofs.NestedVecOutputStorage
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

theorem nestedVec_metadata_zip (children : List (List UInt8 × TierCAllocation)) :
    (children.map Prod.fst).zip (children.map Prod.snd) = children := by
  induction children with
  | nil => rfl
  | cons child rest ih => obtain ⟨v, a⟩ := child; simp [ih]

/-- Actual initialized C descriptor bytes, complete grown outer ownership and
every decoded child allocation satisfy the existing reviewed nested output. -/
theorem nestedVec_output_reviewed (h : HeapContext) (n : Nat)
    (children : List (List UInt8 × TierCAllocation)) (out data : BitVec 64)
    (capacity consumed : Nat) (budget : MallocngBudget) (hne : children ≠ [])
    (hc : capacity = tierCVecCapacity 4 0 children.length) (hb : 24 * capacity < 2^63)
    (hchildren : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length ∧
      child.2.capacity < 2^63 ∧ (child.2.capacity = 0 → child.2.data = 1#64))
    (hbudget : TierCHeapBudgetPost h n [] (24 * capacity :: children.map (fun child => child.2.capacity)) budget) :
    pointsToBytes out ((heapRecord data.toNat capacity
      ⟨tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd), children.length, consumed, 0⟩).map UInt8.toBitVec) ∗
      pointsToBytes data ((tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd)).map UInt8.toBitVec) ∗
      nestedDecodedOuter h.iface h.γ data capacity children.length ∗ nestedDecodedTokens h.iface h.γ children ⊢
      tierCNestedOutput h n out ⟨children.map Prod.fst, consumed, 0⟩ budget := by
  have hbounds := tierCVecCapacity_fresh_bounds 4 (by decide) children.length
  have hpos := List.length_pos_iff.mpr hne
  have hcap : capacity ≠ 0 := by omega
  have hshape : TierCFreshVecShape data 8 children.length capacity := by
    constructor <;> intro hz <;> omega
  have hfull : (children.map Prod.snd).length = (children.map Prod.fst).length ∧
      TierCFreshVecShape data 8 (children.map Prod.fst).length capacity ∧
      capacity = tierCVecCapacity 4 0 (children.map Prod.fst).length ∧
      TierCHeapBudgetPost h n [] (24 * capacity :: (children.map Prod.snd).map (·.capacity)) budget := by
    simpa only [List.length_map, List.map_map, Function.comp_def] using
      And.intro (Eq.refl children.length) (And.intro hshape (And.intro hc hbudget))
  simp only [tierCNestedOutput, NestedResult.error, ne_eq, not_true_eq_false, ↓reduceIte,
    NestedResult.values, NestedResult.consumed]
  apply Entails.sepExists_right data
  apply Entails.sepExists_right capacity
  apply Entails.sepExists_right (children.map Prod.snd)
  simp only [List.length_map, nestedVec_metadata_zip]
  apply Entails.trans (Q :=
    pointsToBytes out ((heapRecord data.toNat capacity
      ⟨tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd), children.length, consumed, 0⟩).map UInt8.toBitVec) ∗
      (pointsToBytes data ((tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd)).map UInt8.toBitVec) ∗
        nestedDecodedOuter h.iface h.γ data capacity children.length) ∗
      nestedDecodedTokens h.iface h.γ children) (by sep_entail)
  have ho := nestedVec_outer_storage_reviewed h (children.map Prod.fst) (children.map Prod.snd) data capacity
    (by simp) (by simpa only [List.length_map] using hc ▸ hbounds.1) hcap hb
  simp only [List.length_map] at ho
  apply Entails.trans (sepConj_mono_right (sepConj_mono ho (nestedDecodedTokens_reviewed h children hchildren)))
  apply Entails.trans (Entails.pure_right hfull (Entails.refl _))
  simp only [List.length_map] at *
  sep_entail

end CaseStudies.AlloyRlp.Proofs
