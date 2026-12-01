module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeMap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual large-user mapping leaves room for metadata inside the
unchanged step envelope, including the real req+20 and page-rounding overhead. -/
theorem tierCAllocatorMallocLarge_map_bound (h : HeapContext) (n : TierCFundingProfile) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) :
    pageAlignUp (req + 20) + 8192 ≤ tierCFundingStepReserve h n := by
  have hm : pageAlignUp (req + 20) ≤ pageAlignUp (tierCFundingMaxRequest n + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
  omega

/-- Actual large-malloc mmap under the original reviewed resources. Current
conservation/RW cover derive physical room, and current mapped coverage derives
the VA gap. No local success, physical-capacity or syscall policy premise. -/
theorem tierCAllocatorVm_malloc_large_map_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat) (errno : BitVec 32)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx20 : (s0.readReg64 .x20).toNat = req)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 512#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (s0.readReg64 .x20 + 20#64)) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno (req + 20)).post () s0 sf)) := by
  have hb := tierCAllocatorMallocLarge_map_bound h n req hreq
  have hr := tierCAllocator_current_step_reserve h n sInit s0 b ivs hf hcost hsum hconserve hcover
  have hpos : 4096 ≤ pageAlignUp (req + 20) := by unfold pageAlignUp PAGE_SIZE; omega
  have hg := tierCAllocator_current_gap h n sInit s0 b ivs (pageAlignUp (req + 20))
    hf hcost hcount hlen hsum hmapped hpos (pageAlignUp_dvd _) (by omega)
  exact tierCAllocatorVm_malloc_large_map_total s0 req errno (Nat.le_trans hreq hf.1)
    hx20 hpc hrun hsp hcl hg (by omega)

/-- The actual successful raw mmap supplies the pending-prefix facts for the
next metadata call, with its real physical reserve derived from the same
original reviewed allowance. The exact raw request overhead is retained. -/
theorem tierCAllocatorMallocLarge_map_metadata_resources
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat)
    (errno : BitVec 32) (R : SepProp)
    (hreq : req ≤ tierCFundingMaxRequest n) (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno (req + 20)).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw sInit ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
    MallocngMappedDelta 1 (pageAlignUp (req + 20)) s0.mem sf.mem ∧
    8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail - 4096 := by
  have ⟨hc, hu⟩ := tierCAllocatorVm_mmapRw_accounting s0.tpidrEl0 errno (req + 20) s0 sf R ivs hm
  have hdelta : MallocngMappedDelta 1 (pageAlignUp (req + 20)) s0.mem sf.mem := by
    simp only [tierCAllocatorVmMmapRwSpec, sepExists_sepConj_left, satisfies_sepExists] at hm
    obtain ⟨_, hm⟩ := hm
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hm
    exact hm.1.2.2.2.2.2.2.2.1
  have hcf := hc.trans hconserve
  have hr := tierCAllocatorMeta_pending_physical h n sInit s0 sf b ivs 1 (pageAlignUp (req + 20))
    hf hcost hsum hcover hu hdelta hcf (tierCAllocatorMallocLarge_map_bound h n req hreq)
  exact ⟨hcf, hu, hdelta, hr⟩

end CaseStudies.AlloyRlp.Proofs
