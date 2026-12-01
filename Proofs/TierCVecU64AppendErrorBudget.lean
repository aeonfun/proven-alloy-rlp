module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendBudget
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- The wrapper frees exactly the current capacity after any failed prefix;
the empty prefix has no allocation to free. -/
def tierCU64AppendReleasedBudget (values : List Nat) (b : MallocngBudget) : MallocngBudget :=
  let after := tierCU64AppendRunBudget 0 [] values b
  if values = [] then after
  else mallocngFreeBudget false (8 * tierCVecCapacity 4 0 values.length) after

/-- Cleanup restores the original live allocation count/cost and retains the
actual successful-prefix peaks within every unchanged reviewed error clause. -/
theorem tierCU64AppendReleasedBudget_reviewed_post (h : HeapContext) (n : Nat)
    (values : List Nat) (hn : values.length ≤ n) :
    TierCHeapBudgetPost h n [] [] (tierCU64AppendReleasedBudget values h.budget) := by
  have hs := tierCU64AppendRunBudget_reviewed_post h n values hn
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  by_cases hz : values = []
  · subst values
    simpa [tierCU64AppendReleasedBudget, tierCU64AppendRunBudget, tierCVecCapacity,
      TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost] using hs
  · have hlen : values.length ≠ 0 := by simpa using hz
    have hcap : tierCVecCapacity 4 0 values.length ≠ 0 := by omega
    have hr : 8 * tierCVecCapacity 4 0 values.length ≠ 0 := by omega
    simp [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, hr,
      tierCU64AppendReleasedBudget, hz, mallocngFreeBudget] at hs ⊢
    omega

/-- The pure failed-parser prefix supplies the cleanup budget bound directly
from input length; no restriction on malformed payloads is assumed. -/
theorem tierCU64AppendErrorBudget_reviewed_post (h : HeapContext) (n fuel : Nat)
    (bytes : List UInt8) (hn : bytes.length ≤ n) :
    TierCHeapBudgetPost h n [] []
      (tierCU64AppendReleasedBudget (tierCU64AppendAccepted fuel bytes) h.budget) :=
  tierCU64AppendReleasedBudget_reviewed_post h n _
    (Nat.le_trans (tierCU64AppendAccepted_length fuel bytes) hn)

end CaseStudies.AlloyRlp.Proofs
