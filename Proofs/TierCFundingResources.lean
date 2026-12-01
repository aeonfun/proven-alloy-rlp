module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The refined physical footprint retains the original VA envelope. -/
theorem tierCFunding_footprint_le_coarse (h : HeapContext) (p : TierCFundingProfile) :
    tierCFundingFootprint h p ≤
      MallocngBaseOverhead + MallocngLinearFactor * tierCFundingPeakCost h p := by
  unfold tierCFundingFootprint
  dsimp only
  split <;> omega

theorem tierCFunding_stepBound_le (h : HeapContext) (p : TierCFundingProfile) (request peak : Nat)
    (hr : request ≤ tierCFundingMaxRequest p) (hp : peak ≤ tierCFundingPeakCount h p) :
    MallocngStepBound request peak ≤ tierCFundingStepReserve h p :=
  tierC_stepBound_le h p.toTierCResourceProfile request peak hr hp

theorem tierCFunding_resources_gap (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak sz : Nat)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCFundingPeakCost h n)
    (hpn : budget.peakCount ≤ tierCFundingPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      tierCFundingFootprint h n)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCFundingMaxRequest n) (hp : peak ≤ tierCFundingPeakCount h n)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ MallocngStepBound request peak) :
    MallocngHasGap sf.mem sz := by
  obtain ⟨delta, hdl, hds, hdc⟩ := hd
  let total := (h.staticIvs ++ ivs) ++ delta
  have hcov : ∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals total a := by
    intro a hm
    rcases hdc a hm with hold | ⟨iv, hiv, hin⟩
    · obtain ⟨iv, hiv, hin⟩ := hc a hold
      exact ⟨iv, List.mem_append_left _ hiv, hin⟩
    · exact ⟨iv, List.mem_append_right _ hiv, hin⟩
  have hstep := tierCFunding_stepBound_le h n request peak hr hp
  have hlen : total.length ≤ h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h n := by
    simp only [total, List.length_append]
    omega
  have hcost := tierCFunding_footprint_le_coarse h n
  have hsum : (total.map Prod.snd).sum ≤
      (h.staticIvs.map Prod.snd).sum + tierCFundingMappedReserve h n := by
    simp only [total, List.map_append, List.sum_append]
    unfold tierCFundingMappedReserve
    omega
  have hmul : total.length * (sz + PAGE_SIZE) ≤
      (h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h n) * (tierCFundingStepReserve h n + 4096) :=
    Nat.mul_le_mul hlen (by change sz + 4096 ≤ _; omega)
  have hfit : MMAP_MIN_ADDR + (total.map Prod.snd).sum +
      total.length * (sz + PAGE_SIZE) + sz ≤ 2^48 := by
    have hv := hf.2.2.2.2
    unfold tierCFundingVirtualReserve at hv
    change 65536 + _ + _ + _ ≤ _
    omega
  exact hasGap_of_mappedIntervals hcov hs ha hfit


/-- Coarse funding is definitionally the previous independent profile. -/
theorem TierCFundingResourcesFit_coarse_strengthens (h : HeapContext)
    (p : TierCResourceProfile) (s : State) :
    TierCFundingResourcesFit h (tierCFundingCoarse p) s ↔ TierCProfileResourcesFit h p s :=
  Iff.rfl

/-- Selecting the count-refined physical bound covers every old-profile state. -/
theorem tierCFundingResourcesFit_refine (h : HeapContext) (p : TierCResourceProfile) (s : State)
    (hf : TierCProfileResourcesFit h p s) :
    TierCFundingResourcesFit h ⟨p, true⟩ s := by
  refine ⟨hf.1, ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  have hb := tierCFunding_footprint_le_coarse h ⟨p, true⟩
  have hp := hf.2.1
  unfold tierCFundingPhysicalReserve
  change tierCFundingFootprint h ⟨p, true⟩ + tierCProfileStepReserve h p +
    tierCProfileStepReserve h p ≤ _
  change tierCFundingFootprint h ⟨p, true⟩ ≤
    MallocngBaseOverhead + MallocngLinearFactor * tierCProfilePeakCost h p at hb
  unfold tierCProfileMappedReserve at hp
  omega

end CaseStudies.AlloyRlp.Proofs
