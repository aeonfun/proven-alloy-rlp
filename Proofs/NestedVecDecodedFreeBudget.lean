module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDispatch
public import CaseStudies.AlloyRlp.Proofs.NestedVecCopiedFreeBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Exact capacity-sized release of decoded children. Repeated reallocations
change the final capacity but introduce no fictitious live blocks at cleanup. -/
theorem nestedDecodedFreeBudget_fields (children : List (List UInt8 × TierCAllocation))
    (b : MallocngBudget) :
    let requests := children.map (fun child => child.2.capacity)
    let after := nestedDecodedFreeBudget children b
    after.liveCount = b.liveCount - tierCBlockCount requests ∧
    after.liveCost = b.liveCost - tierCBlockCost requests ∧
    after.peakCount = b.peakCount ∧ after.peakCost = b.peakCost := by
  induction children generalizing b with
  | nil => simp [nestedDecodedFreeBudget, tierCBlockCount, tierCBlockCost]
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    have ht := ih (nestedDecodedNextFreeBudget a.capacity b)
    by_cases hc : a.capacity = 0
    · simpa [nestedDecodedFreeBudget, nestedDecodedNextFreeBudget, hc] using ht
    · simp only [nestedDecodedFreeBudget, List.map_cons, tierCBlockCount_cons,
        tierCBlockCost_cons, hc, ↓reduceIte, nestedDecodedNextFreeBudget,
        mallocngFreeBudget, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      omega

/-- Child and outer cleanup consume exactly all current live capacities and
retain the historical peaks reached by real allocation and realloc calls. -/
theorem nestedDecodedErrorBudget_fields (capacity : Nat)
    (children : List (List UInt8 × TierCAllocation)) (b : MallocngBudget) :
    let requests := 24 * capacity :: children.map (fun child => child.2.capacity)
    let after := nestedDecodedErrorBudget capacity children b
    after.liveCount = b.liveCount - tierCBlockCount requests ∧
    after.liveCost = b.liveCost - tierCBlockCost requests ∧
    after.peakCount = b.peakCount ∧ after.peakCost = b.peakCost := by
  have hf := nestedDecodedFreeBudget_fields children b
  dsimp only at hf ⊢
  by_cases hc : 24 * capacity = 0
  · simpa [nestedDecodedErrorBudget, nestedDecodedNextFreeBudget, hc] using hf
  · simp only [nestedDecodedErrorBudget, nestedDecodedNextFreeBudget, hc,
      tierCBlockCount_cons, tierCBlockCost_cons, ↓reduceIte,
      mallocngFreeBudget, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Exact release accounting is independent of allocation order. The loop
must establish the live equations from its real allocation history; cleanup
then restores that original budget and leaves both historical peaks intact. -/
theorem nestedDecodedErrorBudget_released (capacity : Nat)
    (children : List (List UInt8 × TierCAllocation)) (initial current : MallocngBudget)
    (hcount : current.liveCount = initial.liveCount +
      tierCBlockCount (24 * capacity :: children.map (fun child => child.2.capacity)))
    (hcost : current.liveCost = initial.liveCost +
      tierCBlockCost (24 * capacity :: children.map (fun child => child.2.capacity))) :
    let after := nestedDecodedErrorBudget capacity children current
    after.liveCount = initial.liveCount ∧ after.liveCost = initial.liveCost ∧
    after.peakCount = current.peakCount ∧ after.peakCost = current.peakCost := by
  have hf := nestedDecodedErrorBudget_fields capacity children current
  dsimp only at hf ⊢
  omega

end CaseStudies.AlloyRlp.Proofs
