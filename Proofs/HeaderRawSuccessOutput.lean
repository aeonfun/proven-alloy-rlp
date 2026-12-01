module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSuccessRun

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Repack the actual exact output allocation into the unchanged reviewed
raw-list ownership and budget postcondition. -/
theorem raw_success_output (h : HeapContext) (n : Nat) (out data : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat)
    (hne : spans ≠ []) (hc : spans.length ≤ n)
    (hsize : 16 * spans.length < 2^63)
    (hn : data ≠ 0#64) (ha : 16 ∣ data.toNat)
    (hb : data.toNat + 16 * spans.length < 2^64) :
    pointsToBytes out ((rawRecord data.toNat spans.length
        {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
      h.iface.Block h.γ data (16 * spans.length) ∗ rawSpanDescriptors data spans ⊢
    tierCRawOutput h n out {kind := 1, length := spans.length, spans, consumed}
      (mallocngFreeBudget false (16 * spans.length)
        (mallocngAllocBudget true (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length) h.budget))) := by
  have hpos : 0 < spans.length := List.length_pos_iff.mpr hne
  have halign : data.toNat % 8 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) ha)
  have hbudget := raw_budget_two_alloc_free h n spans.length hc hpos
  simp only [tierCRawOutput, Nat.reduceEqDiff, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  apply Entails.sepExists_right data
  apply Entails.sepExists_right spans.length
  simp only [tierCOwnedVec, rawSpanBytes_length, Nat.le_refl, true_and,
    halign, hsize, Nat.le_of_lt hb, and_self,
    tierCVecStorage, Nat.ne_of_gt hpos, ↓reduceIte,
    Nat.sub_self, memRegion_zero, sepConj_emp]
  have hshape : TierCFreshVecShape data 8 spans.length spans.length := by
    simp [TierCFreshVecShape, Nat.ne_of_gt hpos]
  rw [rawSpanDescriptors_bytes]
  have hp :
      pointsToBytes out ((rawRecord data.toNat spans.length
        {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
        h.iface.Block h.γ data (16 * spans.length) ∗
        pointsToBytes data ((rawSpanBytes spans).map UInt8.toBitVec) ⊢
      ⌜data ≠ 0#64 ∧ True⌝ ∗ ⌜TierCFreshVecShape data 8 spans.length spans.length ∧
        TierCHeapBudgetPost h n [] [16 * spans.length]
          (mallocngFreeBudget false (16 * spans.length)
            (mallocngAllocBudget true (16 * spans.length)
              (mallocngAllocBudget true (16 * spans.length) h.budget)))⌝ ∗
      pointsToBytes out ((rawRecord data.toNat spans.length
        {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
        h.iface.Block h.γ data (16 * spans.length) ∗
        pointsToBytes data ((rawSpanBytes spans).map UInt8.toBitVec) :=
    Entails.pure_right ⟨hn, trivial⟩ (Entails.pure_right ⟨hshape, hbudget⟩ (Entails.refl _))
  exact Entails.trans hp (by sep_entail)

end CaseStudies.AlloyRlp.Proofs.Raw
