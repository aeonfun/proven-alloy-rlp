module

public import CaseStudies.AlloyRlp.Proofs.TierCFundingResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Smaller independent funding limits admit every state of the larger profile. -/
theorem tierCProfileResourcesFit_mono (h : HeapContext) (small large : TierCResourceProfile)
    (s : State) (hr : small.maxRequest ≤ large.maxRequest)
    (hn : small.addedCount ≤ large.addedCount) (hk : small.addedCost ≤ large.addedCost)
    (hf : TierCProfileResourcesFit h large s) : TierCProfileResourcesFit h small s := by
  have hpc : tierCProfilePeakCount h small ≤ tierCProfilePeakCount h large := by
    unfold tierCProfilePeakCount tierCProfileAddedCount; omega
  have hcost : tierCProfilePeakCost h small ≤ tierCProfilePeakCost h large := by
    unfold tierCProfilePeakCost tierCProfileAddedCost; omega
  have hstep : tierCProfileStepReserve h small ≤ tierCProfileStepReserve h large := tierC_stepBound_le h large (tierCProfileMaxRequest small) (tierCProfilePeakCount h small) hr hpc
  have hmap : tierCProfileMappedReserve h small ≤ tierCProfileMappedReserve h large := by
    have hm := Nat.mul_le_mul_left MallocngLinearFactor hcost
    unfold tierCProfileMappedReserve; omega
  have hvirtual : tierCProfileVirtualReserve h small ≤ tierCProfileVirtualReserve h large := by
    have hm := Nat.mul_le_mul
      (show h.staticIvs.length + 80 + 2 * tierCProfilePeakCount h small ≤
        h.staticIvs.length + 80 + 2 * tierCProfilePeakCount h large by omega)
      (show tierCProfileStepReserve h small + 4096 ≤ tierCProfileStepReserve h large + 4096 by omega)
    unfold tierCProfileVirtualReserve; omega
  exact ⟨Nat.le_trans hr hf.1, by have := hf.2.1; omega,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hvirtual hf.2.2.2.2⟩

/-- The fixed two-malloc profile weakens the original whole-word-slice precondition. -/
theorem tierCWordEncodeResourcesFit_of_heap (h : HeapContext) (words : Nat) (s : State)
    (hf : TierCHeapResourcesFit h (8 * words) s) :
    TierCProfileResourcesFit h (tierCWordEncodeProfile words) s := by
  apply tierCProfileResourcesFit_mono h _ (tierCDefaultProfile (8 * words)) s (hf := hf)
  · change 16 * (words + 1) ≤ 64 * (8 * words) + 256; omega
  · change 1 ≤ (8 * words) / 2 + 8; omega
  · change max (8 * words) VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤
      ((8 * words) / 2 + 8) * VerifiedLibraries.Mallocng.MallocngMinBlockCost + (64 * (8 * words) + 256)
    unfold VerifiedLibraries.Mallocng.MallocngMinBlockCost; omega

/-- Maximum per-call reserve grows by two bytes per borrowed word byte.
The live-block count is fixed by the entry heap. -/
theorem tierCWordEncode_step_linear (h : HeapContext) (words : Nat) :
    tierCProfileStepReserve h (tierCWordEncodeProfile words) ≤
      16 * words + 33566735 + 4096 * tierCRawPeakCount h := by
  have hp : pageAlignUp (16 * (words + 1) + 8192) ≤
      16 * (words + 1) + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  unfold tierCProfileStepReserve tierCProfileMaxRequest tierCProfilePeakCount tierCProfileAddedCount
    tierCWordEncodeProfile MallocngStepBound MallocngBaseOverhead tierCRawPeakCount
  dsimp only at *
  omega

/-- Physical reserve has slope 52 bytes per borrowed input byte. Everything
else depends only on the entry heap, including its unrelated live allocations. -/
theorem tierCWordEncode_physical_linear (h : HeapContext) (words : Nat) :
    tierCProfileMappedReserve h (tierCWordEncodeProfile words) +
      tierCProfileStepReserve h (tierCWordEncodeProfile words) ≤
    52 * (8 * words) + 100687902 +
      48 * max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) +
      8192 * tierCRawPeakCount h := by
  have hs := tierCWordEncode_step_linear h words
  have hc : tierCProfilePeakCost h (tierCWordEncodeProfile words) ≤
      8 * words + max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) := by
    simp only [tierCProfilePeakCost, tierCProfileAddedCost, tierCWordEncodeProfile]; omega
  have hm := Nat.mul_le_mul_left 48 hc
  unfold tierCProfileMappedReserve MallocngBaseOverhead MallocngLinearFactor
  omega

/-- VA reserve is linear for each fixed entry heap and static mapping cover. -/
theorem tierCWordEncode_virtual_linear (h : HeapContext) (words : Nat) :
    let k := h.staticIvs.length + 80 + 2 * tierCRawPeakCount h
    let base := 33566735 + 4096 * tierCRawPeakCount h
    tierCProfileVirtualReserve h (tierCWordEncodeProfile words) ≤
      (416 + 16 * k) * words + 65536 + (h.staticIvs.map Prod.snd).sum +
        33554432 + 48 * max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) +
        (k + 2) * base + k * 4096 := by
  dsimp only
  have hs := tierCWordEncode_step_linear h words
  have hc : tierCProfilePeakCost h (tierCWordEncodeProfile words) ≤
      8 * words + max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) := by
    simp only [tierCProfilePeakCost, tierCProfileAddedCost, tierCWordEncodeProfile]; omega
  have hm := Nat.mul_le_mul_left 48 hc
  have hk := Nat.mul_le_mul_left (h.staticIvs.length + 80 + 2 * tierCRawPeakCount h)
    (show tierCProfileStepReserve h (tierCWordEncodeProfile words) + 4096 ≤
      16 * words + (33566735 + 4096 * tierCRawPeakCount h) + 4096 by omega)
  have hcount : tierCProfilePeakCount h (tierCWordEncodeProfile words) = tierCRawPeakCount h := rfl
  unfold tierCProfileVirtualReserve tierCProfileMappedReserve MallocngBaseOverhead MallocngLinearFactor
  rw [hcount]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
  omega

/-- Every caller covered by the previous word-encoder precondition remains
covered; the two live-buffer and request limits are identical. -/
theorem tierCWordEncodeFundingResourcesFit_of_profile (h : HeapContext) (words : Nat) (s : State)
    (hf : TierCProfileResourcesFit h (tierCWordEncodeProfile words) s) :
    TierCFundingResourcesFit h (tierCWordEncodeFundingProfile words) s := by
  refine ⟨hf.1, ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  have hb := tierCFunding_footprint_le_coarse h (tierCWordEncodeFundingProfile words)
  have hp := hf.2.1
  unfold tierCFundingPhysicalReserve
  change tierCFundingFootprint h (tierCWordEncodeFundingProfile words) +
    tierCProfileStepReserve h (tierCWordEncodeProfile words) +
    tierCProfileStepReserve h (tierCWordEncodeProfile words) ≤ _
  unfold tierCProfileMappedReserve at hp
  change tierCFundingFootprint h (tierCWordEncodeFundingProfile words) ≤
    MallocngBaseOverhead + MallocngLinearFactor * tierCProfilePeakCost h (tierCWordEncodeProfile words) at hb
  omega

theorem tierCWordEncodeFundingResourcesFit_of_heap (h : HeapContext) (words : Nat) (s : State)
    (hf : TierCHeapResourcesFit h (8 * words) s) :
    TierCFundingResourcesFit h (tierCWordEncodeFundingProfile words) s :=
  tierCWordEncodeFundingResourcesFit_of_profile h words s
    (tierCWordEncodeResourcesFit_of_heap h words s hf)

/-- Physical slope is five bytes per borrowed word byte. The remaining
constant depends on the entry heap, including its historical metadata count. -/
theorem tierCWordEncodeFunding_physical_linear (h : HeapContext) (words : Nat) :
    tierCFundingPhysicalReserve h (tierCWordEncodeFundingProfile words) ≤
      5 * (8 * words) + 91291678 +
      max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) +
      24576 * ((88 + 8 * tierCRawPeakCount h) / 101) +
      1056768 * tierCRawPeakCount h := by
  have hs := tierCWordEncode_step_linear h words
  have hc : tierCFundingPeakCost h (tierCWordEncodeFundingProfile words) ≤
      8 * words + max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) := by
    simp only [tierCFundingPeakCost, tierCFundingAddedCost, tierCWordEncodeFundingProfile,
      tierCWordEncodeProfile]; omega
  have hb : tierCFundingFootprint h (tierCWordEncodeFundingProfile words) ≤
      tierCCountFootprint (tierCFundingPeakCost h (tierCWordEncodeFundingProfile words))
        (tierCRawPeakCount h) := by
    change min _ _ ≤ _
    exact Nat.min_le_right _ _
  change tierCFundingStepReserve h (tierCWordEncodeFundingProfile words) ≤ _ at hs
  unfold tierCFundingPhysicalReserve tierCCountFootprint at *
  omega

end CaseStudies.AlloyRlp.Proofs
