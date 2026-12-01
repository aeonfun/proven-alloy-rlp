module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorGrow
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- At a full outer vector, each decoded integer consumed at least one input
byte. The original reviewed request envelope supplies every numeric guard
needed by the real width-eight growth routines. -/
theorem tierCVecU64_grow_resources (h : HeapContext) (n capacity : Nat) (s : State)
    (hfit : TierCHeapResourcesFit h n s) (hcount : capacity ≤ n) :
    capacity < 2^59 ∧ max (2 * capacity) 4 < 2^60 ∧
      8 * max (2 * capacity) 4 ≤ tierCMaxRequest n ∧
      8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
  have hrequest : 8 * max (2 * capacity) 4 ≤ tierCMaxRequest n := by
    unfold tierCMaxRequest
    omega
  exact ⟨by omega, by omega, hrequest, Nat.le_trans hrequest hfit.1⟩
theorem tierCVecU64_grow_funding_resources (h : HeapContext) (n capacity : Nat) (s : State)
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) s) (hcount : capacity ≤ n) :
    capacity < 2^59 ∧ max (2 * capacity) 4 < 2^60 ∧
      8 * max (2 * capacity) 4 ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n) ∧
      8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  change 16 * n + 32 ≤ 0x7fffffffffffeffe at hm
  have hrequest : 8 * max (2 * capacity) 4 ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n) := by
    simp only [tierCFundingMaxRequest, tierCU64DecodeFundingProfile]
    omega
  exact ⟨by omega, by omega, hrequest, Nat.le_trans hrequest hfit.1⟩

end CaseStudies.AlloyRlp.Proofs
