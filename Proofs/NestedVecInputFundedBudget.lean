module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The complete outer/child copy allocation history stays within the
unchanged reviewed envelope, including every temporary peak. -/
theorem nestedInput_funded_peaks (h : HeapContext) (values : List (List UInt8)) :
    let b := nestedInputBudget values (mallocngAllocBudget true (24 * values.length) h.budget)
    b.peakCost ≤ tierCPeakCost h (tierCNestedSize values) ∧
      b.peakCount ≤ tierCPeakCount h (tierCNestedSize values) := by
  have ha := nestedInputBudget_fields values
    (mallocngAllocBudget true (24 * values.length) h.budget)
  have hcount := tierCBlockCount_bound (values.map List.length)
  have hcost := tierCBlockCost_bound (values.map List.length)
  simp only [List.length_map] at hcount hcost
  simp only [mallocngAllocBudget, ↓reduceIte] at ha
  dsimp only
  simp only [mallocngAllocBudget, ↓reduceIte]
  unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest tierCNestedSize
  simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost] at *
  omega

end CaseStudies.AlloyRlp.Proofs
