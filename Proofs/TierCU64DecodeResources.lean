module

public import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources
public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The new profile covers every state admitted by the previous consumed-item
resource precondition, while retaining exactly its mapping constraints. -/
theorem tierCU64DecodeFundingResourcesFit_of_heap (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) :
    TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) s := by
  apply tierCFundingResourcesFit_refine h (tierCU64DecodeFundingProfile n).toTierCResourceProfile s
  apply tierCProfileResourcesFit_mono h _ (tierCDefaultProfile n) s (hf := hf)
  · change 16 * n + 32 ≤ 64 * n + 256; omega
  · change 2 ≤ n / 2 + 8; omega
  · change 32 * n + 131136 ≤ (n / 2 + 8) * VerifiedLibraries.Mallocng.MallocngMinBlockCost + (64 * n + 256)
    unfold VerifiedLibraries.Mallocng.MallocngMinBlockCost; omega

/-- Resource indices can be bounded by the outer item even when its contents
lead to an error after an arbitrary successfully appended prefix. -/
theorem tierCU64DecodeFundingResourcesFit_mono (h : HeapContext) (small large : Nat) (s : State)
    (hn : small ≤ large) (hf : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile large) s) :
    TierCFundingResourcesFit h (tierCU64DecodeFundingProfile small) s := by
  have hr : tierCFundingMaxRequest (tierCU64DecodeFundingProfile small) ≤
      tierCFundingMaxRequest (tierCU64DecodeFundingProfile large) := by
    simp only [tierCFundingMaxRequest, tierCU64DecodeFundingProfile]; omega
  have hc : tierCFundingPeakCount h (tierCU64DecodeFundingProfile small) =
      tierCFundingPeakCount h (tierCU64DecodeFundingProfile large) := rfl
  have hk : tierCFundingPeakCost h (tierCU64DecodeFundingProfile small) ≤
      tierCFundingPeakCost h (tierCU64DecodeFundingProfile large) := by
    simp only [tierCFundingPeakCost, tierCFundingAddedCost, tierCU64DecodeFundingProfile]; omega
  have hs := tierCFunding_stepBound_le h (tierCU64DecodeFundingProfile large) _ _ hr (Nat.le_of_eq hc)
  change tierCFundingStepReserve h (tierCU64DecodeFundingProfile small) ≤
    tierCFundingStepReserve h (tierCU64DecodeFundingProfile large) at hs
  have hphys : tierCFundingPhysicalReserve h (tierCU64DecodeFundingProfile small) ≤
      tierCFundingPhysicalReserve h (tierCU64DecodeFundingProfile large) := by
    have hk48 := Nat.mul_le_mul_left MallocngLinearFactor hk
    change min (MallocngBaseOverhead + MallocngLinearFactor *
        tierCFundingPeakCost h (tierCU64DecodeFundingProfile small))
        (tierCCountFootprint (tierCFundingPeakCost h (tierCU64DecodeFundingProfile small))
          (tierCFundingPeakCount h (tierCU64DecodeFundingProfile small))) +
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile small) +
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile small) ≤
      min (MallocngBaseOverhead + MallocngLinearFactor *
        tierCFundingPeakCost h (tierCU64DecodeFundingProfile large))
        (tierCCountFootprint (tierCFundingPeakCost h (tierCU64DecodeFundingProfile large))
          (tierCFundingPeakCount h (tierCU64DecodeFundingProfile large))) +
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile large) +
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile large)
    rw [hc]
    unfold tierCCountFootprint
    omega
  have hv : tierCFundingVirtualReserve h (tierCU64DecodeFundingProfile small) ≤
      tierCFundingVirtualReserve h (tierCU64DecodeFundingProfile large) := by
    have hk48 := Nat.mul_le_mul_left MallocngLinearFactor hk
    have hm := Nat.mul_le_mul_left
      (h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h (tierCU64DecodeFundingProfile large))
      (Nat.add_le_add_right hs 4096)
    unfold tierCFundingVirtualReserve tierCFundingMappedReserve
    rw [hc]
    omega
  exact ⟨Nat.le_trans hr hf.1, Nat.le_trans hphys hf.2.1,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hv hf.2.2.2.2⟩

/-- Physical backing grows by at most 64 bytes per consumed input byte. -/
theorem tierCU64DecodeFunding_physical_linear (h : HeapContext) (n : Nat) :
    tierCFundingPhysicalReserve h (tierCU64DecodeFundingProfile n) ≤
      64 * n + 91422846 + max h.budget.peakCost h.budget.liveCost +
      24576 * ((88 + 8 * max h.budget.peakCount (h.budget.liveCount + 2)) / 101) +
      1056768 * max h.budget.peakCount (h.budget.liveCount + 2) := by
  have hpage : pageAlignUp (16 * n + 32 + 8192) ≤ 16 * n + 32 + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  have hs : tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤
      16 * n + 33566751 + 4096 * max h.budget.peakCount (h.budget.liveCount + 2) := by
    unfold tierCFundingStepReserve tierCFundingMaxRequest tierCFundingPeakCount
      tierCFundingAddedCount tierCU64DecodeFundingProfile MallocngStepBound MallocngBaseOverhead
    dsimp only
    omega
  have hb : tierCFundingFootprint h (tierCU64DecodeFundingProfile n) ≤
      tierCCountFootprint (tierCFundingPeakCost h (tierCU64DecodeFundingProfile n))
        (max h.budget.peakCount (h.budget.liveCount + 2)) := by
    change min _ _ ≤ _
    exact Nat.min_le_right _ _
  have hk : tierCFundingPeakCost h (tierCU64DecodeFundingProfile n) ≤
      32 * n + 131136 + max h.budget.peakCost h.budget.liveCost := by
    simp only [tierCFundingPeakCost, tierCFundingAddedCost, tierCU64DecodeFundingProfile]; omega
  unfold tierCFundingPhysicalReserve tierCCountFootprint at *
  omega

/-- The fixed buffer count also makes the full mapped-gap reserve linear. -/
theorem tierCU64DecodeFunding_virtual_linear (h : HeapContext) (n : Nat) :
    let c := max h.budget.peakCount (h.budget.liveCount + 2)
    let k := h.staticIvs.length + 80 + 2 * c
    let base := 33566751 + 4096 * c
    tierCFundingVirtualReserve h (tierCU64DecodeFundingProfile n) ≤
      (1568 + 16 * k) * n + 65536 + (h.staticIvs.map Prod.snd).sum +
      33554432 + 48 * (131136 + max h.budget.peakCost h.budget.liveCost) +
      (k + 2) * base + k * 4096 := by
  dsimp only
  have hpage : pageAlignUp (16 * n + 32 + 8192) ≤ 16 * n + 32 + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  have hs : tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤
      16 * n + 33566751 + 4096 * max h.budget.peakCount (h.budget.liveCount + 2) := by
    unfold tierCFundingStepReserve tierCFundingMaxRequest tierCFundingPeakCount
      tierCFundingAddedCount tierCU64DecodeFundingProfile MallocngStepBound MallocngBaseOverhead
    dsimp only
    omega
  have hk : tierCFundingPeakCost h (tierCU64DecodeFundingProfile n) ≤
      32 * n + 131136 + max h.budget.peakCost h.budget.liveCost := by
    simp only [tierCFundingPeakCost, tierCFundingAddedCost, tierCU64DecodeFundingProfile]; omega
  have hk48 := Nat.mul_le_mul_left 48 hk
  have hm := Nat.mul_le_mul_left
    (h.staticIvs.length + 80 + 2 * max h.budget.peakCount (h.budget.liveCount + 2))
    (Nat.add_le_add_right hs 4096)
  have hcount : tierCFundingPeakCount h (tierCU64DecodeFundingProfile n) =
      max h.budget.peakCount (h.budget.liveCount + 2) := rfl
  unfold tierCFundingVirtualReserve tierCFundingMappedReserve MallocngBaseOverhead MallocngLinearFactor
  rw [hcount]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
  omega

end CaseStudies.AlloyRlp.Proofs
