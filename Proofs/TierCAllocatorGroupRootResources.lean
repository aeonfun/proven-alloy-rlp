module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootMap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Every selected root-group mapping fits the original reviewed step envelope. -/
theorem tierCAllocatorGroupRoot_map_bound (h : HeapContext) (n : TierCFundingProfile) (len : Nat)
    (hlen : len ≤ 1048576) :
    pageAlignUp len + 8192 ≤ tierCFundingStepReserve h n := by
  have hround : pageAlignUp len ≤ 1048576 := by unfold pageAlignUp PAGE_SIZE; omega
  unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
  omega

/-- Actual root-group mmap under the original reviewed resources. Current
conservation/RW cover derive physical room, and current mapped coverage derives
the VA gap. No local success, physical-capacity or syscall policy premise. -/
theorem tierCAllocatorVm_group_root_map_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (len : Nat) (errno : BitVec 32)
    (hLenPos : 0 < len) (hLenMax : len ≤ 1048576) (hx26 : (s0.readReg64 .x26).toNat = len)
    (hpc : s0.pc = tierCGroupMapPl26.base + 1084#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hilen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupMapPC26.rebase tierCGroupMapPl26.base (fun _ => none))
      (tierCGroupMapPl26.base + 1112#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno len).post () s0 sf)) := by
  have hb := tierCAllocatorGroupRoot_map_bound h n len hLenMax
  have hr := tierCAllocator_current_step_reserve h n sInit s0 b ivs hf hcost hsum hconserve hcover
  have hpos : 4096 ≤ pageAlignUp len := by unfold pageAlignUp PAGE_SIZE; omega
  have hg := tierCAllocator_current_gap h n sInit s0 b ivs (pageAlignUp len)
    hf hcost hcount hilen hsum hmapped hpos (pageAlignUp_dvd _) (by omega)
  exact tierCAllocatorVm_group_root_map_total s0 len errno hLenPos hLenMax
    hx26 hpc hrun hsp hcl hg (by omega)

/-- The actual returned root mapping supplies exact pending mapping/physical
conservation and remaining reserves from the original reviewed allowance. -/
theorem tierCAllocatorGroupRoot_map_pending_resources
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (len : Nat)
    (errno : BitVec 32) (R : SepProp)
    (hLenPos : 0 < len) (hLenMax : len ≤ 1048576) (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno len).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw sInit ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
    MallocngMappedDelta 1 (pageAlignUp len) s0.mem sf.mem ∧
    8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail - 4096 := by
  have ⟨hc, hu⟩ := tierCAllocatorVm_mmapRw_accounting s0.tpidrEl0 errno len s0 sf R ivs hm
  have hdelta : MallocngMappedDelta 1 (pageAlignUp len) s0.mem sf.mem := by
    simp only [tierCAllocatorVmMmapRwSpec, sepExists_sepConj_left, satisfies_sepExists] at hm
    obtain ⟨_, hm⟩ := hm
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hm
    exact hm.1.2.2.2.2.2.2.2.1
  have hcf := hc.trans hconserve
  have hr := tierCAllocatorMeta_pending_physical h n sInit s0 sf b ivs 1 (pageAlignUp len)
    hf hcost hsum hcover hu hdelta hcf (tierCAllocatorGroupRoot_map_bound h n len hLenMax)
  exact ⟨hcf, hu, hdelta, hr⟩

end CaseStudies.AlloyRlp.Proofs
