module

public import CaseStudies.AlloyRlp.Proofs.TierCFundingResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option autoImplicit false

/-- Merely selecting the new footprint cannot repair a nested profile that
retains the old 64 KiB minimum cost for each potential child. This is a limit
of this accounting expression, not a lower bound on real memory use. -/
theorem tierCDefault_refined_physical_lower (h : HeapContext) (n : Nat) :
    32768 * n ≤ tierCFundingPhysicalReserve h ⟨tierCDefaultProfile n, true⟩ := by
  have hk : 32768 * n ≤ tierCFundingPeakCost h ⟨tierCDefaultProfile n, true⟩ := by
    simp only [tierCFundingPeakCost, tierCFundingAddedCost, tierCDefaultProfile,
      VerifiedLibraries.Mallocng.MallocngMinBlockCost]
    omega
  have hf : tierCFundingPeakCost h ⟨tierCDefaultProfile n, true⟩ ≤
      tierCFundingFootprint h ⟨tierCDefaultProfile n, true⟩ := by
    unfold tierCFundingFootprint
    dsimp only
    simp only [ite_true]
    apply Nat.le_min.mpr
    constructor
    · unfold MallocngBaseOverhead MallocngLinearFactor
      omega
    · unfold tierCCountFootprint
      omega
  unfold tierCFundingPhysicalReserve
  omega

/-- The generic gap reserve is still quadratic when both the potential child
count and maximum request grow with input size. Refining only the physical
footprint leaves this expression unchanged. -/
theorem tierCDefault_refined_virtual_lower (h : HeapContext) (n : Nat) :
    64 * n * n ≤ tierCFundingVirtualReserve h ⟨tierCDefaultProfile n, true⟩ := by
  have hc : n ≤ h.staticIvs.length + 80 +
      2 * tierCFundingPeakCount h ⟨tierCDefaultProfile n, true⟩ := by
    simp only [tierCFundingPeakCount, tierCFundingAddedCount, tierCDefaultProfile]
    omega
  have hs : 64 * n ≤ tierCFundingStepReserve h ⟨tierCDefaultProfile n, true⟩ + 4096 := by
    have hp := pageAlignUp_le (tierCMaxRequest n + 8192)
    unfold tierCFundingStepReserve tierCFundingMaxRequest tierCDefaultProfile MallocngStepBound
      tierCMaxRequest at *
    dsimp only at *
    omega
  have hm := Nat.mul_le_mul hc hs
  unfold tierCFundingVirtualReserve
  rw [Nat.mul_comm n (64 * n)] at hm
  omega

end CaseStudies.AlloyRlp.Proofs
