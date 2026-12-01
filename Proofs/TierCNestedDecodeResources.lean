module

public import CaseStudies.AlloyRlp.Proofs.TierCNestedAccountingLimits
public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option autoImplicit false

/-- Every consumed-item caller of the preceding nested contract is admitted. -/
theorem tierCNestedDecodeResourcesFit_of_heap (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) : TierCNestedDecodeResourcesFit h n s :=
  tierCFundingResourcesFit_refine h (tierCDefaultProfile n) s hf

/-- Both refinements are monotone in the consumed-item extent. -/
theorem tierCNestedDecodeResourcesFit_mono (h : HeapContext) (small large : Nat) (s : State)
    (hle : small ≤ large) (hf : TierCNestedDecodeResourcesFit h large s) :
    TierCNestedDecodeResourcesFit h small s := by
  obtain ⟨hr, _, hc, hk, hs, _, hv⟩ := tierC_resource_bounds_mono h small large hle
  have hn : tierCCountFootprint (tierCPeakCost h small) (tierCPeakCount h small) ≤
      tierCCountFootprint (tierCPeakCost h large) (tierCPeakCount h large) := by
    have hd := Nat.div_le_div_right (show 88 + 8 * tierCPeakCount h small ≤
      88 + 8 * tierCPeakCount h large by omega) (c := 101)
    have hm := Nat.mul_le_mul_left 24576 hd
    unfold tierCCountFootprint
    omega
  have h48 := Nat.mul_le_mul_left MallocngLinearFactor hk
  have hphys : tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile small) ≤
      tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile large) := by
    change min (MallocngBaseOverhead + MallocngLinearFactor * tierCPeakCost h small)
      (tierCCountFootprint (tierCPeakCost h small) (tierCPeakCount h small)) +
        tierCStepReserve h small + tierCStepReserve h small ≤
      min (MallocngBaseOverhead + MallocngLinearFactor * tierCPeakCost h large)
      (tierCCountFootprint (tierCPeakCost h large) (tierCPeakCount h large)) +
        tierCStepReserve h large + tierCStepReserve h large
    omega
  exact ⟨Nat.le_trans hr hf.1, Nat.le_trans hphys hf.2.1,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hv hf.2.2.2.2⟩

/-- The refined expression still charges the minimum ghost cost per possible
child. This states a remaining proof-accounting limit, not real memory use. -/
theorem tierCNestedDecode_physical_lower (h : HeapContext) (n : Nat) :
    32768 * n ≤ tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile n) :=
  tierCDefault_refined_physical_lower h n

/-- The retained count-times-request gap proof still has a quadratic term. -/
theorem tierCNestedDecode_virtual_lower (h : HeapContext) (n : Nat) :
    64 * n * n ≤ tierCFundingVirtualReserve h (tierCNestedDecodeFundingProfile n) :=
  tierCDefault_refined_virtual_lower h n

/-- A uniform improved physical reserve, with all entry-heap terms explicit.
The coefficient is still too large for the small-constant lane target. -/
theorem tierCNestedDecode_physical_bound (h : HeapContext) (n : Nat) :
    tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile n) ≤
      562368 * n + 91841278 + max h.budget.peakCost h.budget.liveCost +
        1058816 * max h.budget.peakCount (h.budget.liveCount + 8) := by
  let c := tierCPeakCount h n
  have hm : 24576 * ((88 + 8 * c) / 101) ≤ 2048 * c + 24576 := by omega
  have hc : 2 * c ≤ 2 * max h.budget.peakCount (h.budget.liveCount + 8) + n := by
    dsimp only [c, tierCPeakCount, tierCAddedCount]
    omega
  have hk : tierCPeakCost h n ≤ 32832 * n + 524544 +
      max h.budget.peakCost h.budget.liveCost := by
    unfold tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest
      VerifiedLibraries.Mallocng.MallocngMinBlockCost
    omega
  have hp : pageAlignUp (64 * n + 256 + 8192) ≤ 64 * n + 256 + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  have hs : tierCStepReserve h n ≤ 64 * n + 33566975 + 4096 * c := by
    unfold tierCStepReserve tierCMaxRequest MallocngStepBound MallocngBaseOverhead
    change _ ≤ _ + 4096 * tierCPeakCount h n
    omega
  have hb : tierCFundingFootprint h (tierCNestedDecodeFundingProfile n) ≤
      tierCCountFootprint (tierCPeakCost h n) c := Nat.min_le_right _ _
  change _ ≤ 24158208 + 24576 * ((88 + 8 * c) / 101) + 1048576 * c + tierCPeakCost h n at hb
  change tierCFundingFootprint h (tierCNestedDecodeFundingProfile n) + tierCStepReserve h n +
    tierCStepReserve h n ≤ _
  omega

end CaseStudies.AlloyRlp.Proofs
