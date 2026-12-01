module
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodedLayout
public import CaseStudies.AlloyRlp.Proofs.NestedVecGrowDecoded
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedGrowInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Outer authority retains the real tight16 overhead bound through later
reallocations. Individual finished child vectors use reviewed ownership. -/
def nestedDecodedOuterTight (γ : GhostName) (data : BitVec 64) (capacity count : Nat) : SepProp :=
  if capacity = 0 then emp else
    ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
      MallocngTightBlock γ data (24 * capacity) 16 ∗
      memRegion (data + BitVec.ofNat 64 (24 * count)) (24 * (capacity - count))

/-- Initialized descriptor bytes and child tokens split exactly, retaining
the tight outer token needed by every later actual realloc. -/
theorem nestedDecodedOuter_growth_tight (γ : GhostName)
    (record : BitVec 64) (children : List (List UInt8 × TierCAllocation)) (capacity : Nat)
    (hfit : children.length ≤ capacity) :
    nestedDecodedChildren mallocngIface γ record children ∗
        nestedDecodedOuterTight γ record capacity children.length =
      (if capacity = 0 then emp else
        ⌜(MallocngTightInitBlock γ 16).pureWf record (24 * capacity, nestedDecodedRustBytes children)⌝ ∗
        (MallocngTightInitBlock γ 16).interp record (24 * capacity, nestedDecodedRustBytes children)) ∗
        nestedDecodedTokens mallocngIface γ children := by
  by_cases hc : capacity = 0
  · subst capacity
    have he : children = [] := List.length_eq_zero_iff.mp (by omega)
    subst children
    simp [nestedDecodedChildren, nestedDecodedOuterTight, nestedDecodedTokens, sepAll]
  · rw [nestedDecodedChildren_bytes]
    have hle : 24 * children.length ≤ 24 * capacity := by omega
    simp only [nestedDecodedOuterTight, hc, ↓reduceIte, MallocngTightInitBlock,
      nestedDecodedRustBytes_length, hle, and_true]
    apply Entails.antisymm <;> sep_entail

/-- Pure pointer/length well-formedness comes from the owned current outer
allocation, including the typed empty case before the first allocation. -/
theorem nestedDecodedOuterTight_pure (γ : GhostName) (record : BitVec 64)
    (children : List (List UInt8 × TierCAllocation)) (capacity : Nat)
    (hfit : children.length ≤ capacity) :
    nestedDecodedChildren mallocngIface γ record children ∗
        nestedDecodedOuterTight γ record capacity children.length ⊢
      ⌜capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf record
        (24 * capacity, nestedDecodedRustBytes children)⌝ ∗
      (nestedDecodedChildren mallocngIface γ record children ∗
        nestedDecodedOuterTight γ record capacity children.length) := by
  rw [nestedDecodedOuter_growth_tight γ record children capacity hfit]
  by_cases hz : capacity = 0
  · simp only [hz, ne_eq, not_true_eq_false, false_implies]
    exact Entails.pure_right True.intro (Entails.refl _)
  · simp only [ne_eq, hz, ↓reduceIte, not_false_eq_true, true_implies]
    rw [sepConj_assoc]
    apply Entails.pure_left
    intro hwf
    simp only [pure_sepConj_of_true hwf]
    exact Entails.refl _

/-- Final collection or cleanup may forget the extra overhead information;
the reviewed outer token and every spare byte are preserved. -/
theorem nestedDecodedOuterTight_to_outer (γ : GhostName) (data : BitVec 64)
    (capacity count : Nat) : nestedDecodedOuterTight γ data capacity count ⊢
      nestedDecodedOuter mallocngIface γ data capacity count := by
  unfold nestedDecodedOuterTight nestedDecodedOuter
  split
  · exact Entails.refl _
  · exact sepConj_mono_right (sepConj_mono_left
      (mallocngTightBlock_to_token γ data (24 * capacity) 16))

end CaseStudies.AlloyRlp.Proofs
