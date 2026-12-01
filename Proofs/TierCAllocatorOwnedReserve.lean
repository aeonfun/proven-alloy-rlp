module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Current heap ownership supplies the footprint bound at the same roots
as the current resource cover. This derives both reviewed reserves without
an independent model, allocation-success or footprint premise. -/
theorem tierCAllocator_owned_current_reserves (h : HeapContext) (n : Nat)
    (sInit s : State) (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (R : SepProp) (hf : TierCHeapResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n)
    (hcon : physPlusRw s = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s.mem ivs)
    (hm : s.mem ⊨ MallocngEnv mallocngIface γ A tp brkStart b ivs s ∗ R) :
    2 * tierCStepReserve h n ≤ s.physMemAvail := by
  have he := Satisfies.of_sep_left hm
  simp only [MallocngEnv, satisfies_pure_sepConj] at he
  obtain ⟨hp, hh, _⟩ := Satisfies.elim he.2
  have hb := mallocngHeap_footprint_bound γ A tp brkStart s.brk b ivs hp hh
  exact tierCAllocator_current_step_reserve h n sInit s b ivs
    hf hcost (Nat.le_trans hb.2.1.2.1
      (Nat.add_le_add_left (Nat.mul_le_mul_left MallocngLinearFactor hcost) _)) hcon hcov

/-- Actual heap ownership supplies the selected count-refined footprint. -/
theorem tierCAllocator_owned_funding_reserves (h : HeapContext) (n : TierCFundingProfile)
    (sInit s : State) (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (R : SepProp) (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n)
    (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s.mem ivs)
    (hm : s.mem ⊨ MallocngEnv mallocngIface γ A tp brkStart b ivs s ∗ R) :
    2 * tierCFundingStepReserve h n ≤ s.physMemAvail := by
  have he := Satisfies.of_sep_left hm
  simp only [MallocngEnv, satisfies_pure_sepConj] at he
  obtain ⟨hp, hh, _⟩ := Satisfies.elim he.2
  have hb := mallocngHeap_footprint_bound γ A tp brkStart s.brk b ivs hp hh
  have ht := mallocngHeap_ivs_tight_bound γ A tp brkStart s.brk b ivs hp hh
  have hc := Nat.mul_le_mul_left MallocngLinearFactor hcost
  have hm := Nat.mul_le_mul_left 24576 (Nat.div_le_div_right
    (show 88 + 8 * b.peakCount ≤ 88 + 8 * tierCFundingPeakCount h n by omega) (c := 101))
  have hs : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n := by
    unfold tierCFundingFootprint tierCCountFootprint
    dsimp only
    split <;> omega
  exact tierCAllocator_current_step_reserve h n sInit s b ivs hf hcost hs hcon hcov

end CaseStudies.AlloyRlp.Proofs
