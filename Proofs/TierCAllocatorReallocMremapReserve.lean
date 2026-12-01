module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapFunding
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCurrentReserve
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSmallClaims
public import VerifiedLibraries.Mallocng.Proofs.Accounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The concrete current model and its original root-indexed count invariant
derive both reviewed transient reserves before an individual-mmap realloc. -/
theorem realloc_current_reserves (h : HeapContext) (n : Nat) (sInit s : State)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    {base brkStart brk : BitVec 64} {st : MallocngSt}
    (hCount : MallocngCountIvsWF bgt ivs st)
    (hwf : MallocngWF base brkStart brk bgt.liveCost bgt.peakCost st)
    (hf : TierCHeapResourcesFit h n sInit) (hcost : bgt.peakCost ≤ tierCPeakCost h n)
    (hcon : physPlusRw s = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s.mem ivs) :
    2 * tierCStepReserve h n ≤ s.physMemAvail := by
  have hb := (dynamicRootRegions_bounds hwf).2
  have hs : (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * bgt.peakCost := by
    rw [hCount.2.2.1]
    unfold MallocngBaseOverhead
    omega
  exact tierCAllocator_current_step_reserve h n sInit s bgt ivs hf hcost (Nat.le_trans hs
      (Nat.add_le_add_left (Nat.mul_le_mul_left MallocngLinearFactor hcost) _)) hcon hcov

theorem realloc_funding_current_reserves (h : HeapContext) (n : TierCFundingProfile) (sInit s : State)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    {base brkStart brk : BitVec 64} {st : MallocngSt}
    (hCount : MallocngCountIvsWF bgt ivs st)
    (hwf : MallocngWF base brkStart brk bgt.liveCost bgt.peakCost st)
    (hf : TierCFundingResourcesFit h n sInit) (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n)
    (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s.mem ivs) :
    2 * tierCFundingStepReserve h n ≤ s.physMemAvail := by
  have hs := tierCSmallClaims_profile_bytes h n hwf hCount (by decide)
    (tierCSmallClaims_initial hwf) hcost hcount
  rw [← hCount.2.2.1] at hs
  exact tierCAllocator_current_step_reserve h n sInit s bgt ivs hf hcost hs hcon hcov

/-- A real zero-overhead MAYMOVE consumes at most one of those reserves;
the exact syscall refund equation leaves the next reviewed step funded. -/
theorem realloc_mremap_remaining_reserve (h : HeapContext) (n : TierCFundingProfile) (request extra oldLen : Nat)
    (before after : State) (hreq : request ≤ tierCFundingMaxRequest n) (hoff : extra ≤ 4080)
    (hres : 2 * tierCFundingStepReserve h n ≤ before.physMemAvail)
    (hphys : after.physMemAvail = before.physMemAvail + oldLen -
      ((request + extra + 4115) / 4096) * 4096) :
    tierCFundingStepReserve h n ≤ after.physMemAvail := by
  have hb := realloc_mremap_needed_le_reserve h n request extra hreq hoff
  omega

/-- An actually RW-owned old mapping is available after its real non-frozen
unmap, including the equal-size syscall-skip branch. -/
theorem canMap_unmap_rw {m : Memory} {addr : BitVec 64} {len : Nat}
    (hRw : ∀ a, InRegion addr len a → m.perm a = some Perm.rw) :
    (m.unmapNonFrozen addr len).canMap addr len = true := by
  rw [Memory.canMap, Memory.allPerm_iff]
  intro i hi
  have hr : InRegion addr len (addr + BitVec.ofNat 64 i) := by
    unfold InRegion
    have he : addr + BitVec.ofNat 64 i - addr = BitVec.ofNat 64 i := by bv_omega
    rw [he, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  have hp := hRw _ hr
  rw [Memory.perm_unmapNonFrozen]
  simp only [InRegion] at hr
  simp only [hr, hp]
  decide

/-- Tight ownership already carries the complete concrete block bounds,
independently of the initialized-prefix pure predicate. -/
theorem tightInitBlock_wf (γ : GhostName) (al : Nat) (p : BitVec 64)
    (sz : Nat) (bs : List (BitVec 8)) :
    (MallocngTightInitBlock γ al).interp p (sz, bs) ⊢
      ⌜MallocngBlockWf p sz⌝ ∗ (MallocngTightInitBlock γ al).interp p (sz, bs) := by
  apply entails_pure_keep (Q := MallocngBlockToken γ p sz ∗
    (p ↦ₛ bs) ∗ memRegion (p + BitVec.ofNat 64 bs.length) (sz - bs.length))
  apply Entails.trans (sepConj_mono_left (mallocngTightBlock_to_token γ p sz al))
  apply Entails.trans (sepConj_mono_left (mallocngBlock_wf γ p sz))
  exact Entails.of_eq (sepConj_assoc _ _ _)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
