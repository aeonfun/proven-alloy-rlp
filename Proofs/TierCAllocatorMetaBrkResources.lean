module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCurrentReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Real successful first-brk return propagates conservation and current
RW cover and charges exactly its one new page. The original two-step reserve
therefore leaves a full step for the enclosing allocation's remaining work. -/
theorem tierCAllocatorMetaBrkReturnPost_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (Q : SepProp)
    (hi : MallocngCountIvsWF b ivs st)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hp : tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q) :
    let ivsf := dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk)
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
    ivsf.length = ivs.length + 1 ∧
    (ivsf.map Prod.snd).sum = (ivs.map Prod.snd).sum + 4096 ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  rcases hp with ⟨h0, hsp, hcs, hproc, hbrk, hperm, hphys, hc, hup, hno, he⟩
  have ⟨hcf, hcovf⟩ := heap_physical_post sInit s0 sf ivs
    (dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk)) hconserve hcover hup hno hc
  have hfoot := tierCAllocatorMetaAfterBrk_footprint st s0.brk
  have hr := tierCAllocator_current_step_reserve h n sInit s0 b ivs
    hf hpeak hsum hconserve hcover
  have hpage := tierCAllocator_page_le_step_reserve h n
  exact ⟨hcf, hcovf, by simpa only [hi.2.2.1] using hfoot.1,
    by simpa only [hi.2.2.1] using hfoot.2, by omega⟩

/-- Rejected first-brk dispatch keeps exactly the old current cover and
both step reserves. The actual branch store consumes no physical memory. -/
theorem tierCAllocatorMetaBrkReservePost_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (Q : SepProp)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hp : tierCAllocatorMetaBrkReservePost s0 inflight γ brkStart b st sf Q) :
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivs ∧
    2 * tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  rcases hp with ⟨hsp, h20, h24, hcs, hproc, hbrk, hperm, hphys, hc, he⟩
  refine ⟨hc.trans hconserve, ?_, ?_⟩
  · intro a hrw
    exact hcover a (by simpa only [hperm] using hrw)
  · rw [hphys]
    exact tierCAllocator_current_step_reserve h n sInit s0 b ivs
      hf hpeak hsum hconserve hcover

/-- With the original reviewed allowance and actual current prefix
invariants, the whole initialized first-brk path reaches either complete
metadata RET or the real reserve fallback. The actual physical OOM is
excluded; both normal outcomes retain the resources needed to continue. -/
theorem tierCAllocatorVm_meta_grow_complete_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (R : SepProp)
    (hm : s0.mem ⊨ (stackFrame s0 128 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ∗ R) :
    ∃ sf, Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sf ∧
      ((sf.pc = s0.readReg64 .lr ∧ sf.status = .Running ∧
        ∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q ∧
          physPlusRw sf = physPlusRw sInit ∧
          HeapRwCover sInit.mem sf.mem (dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk)) ∧
          tierCFundingStepReserve h n ≤ sf.physMemAvail) ∨
       (sf.pc = tierCMetaExhaustedPl25.base + 324#64 ∧ sf.status = .Running ∧
        ∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaBrkReservePost s0 inflight γ brkStart b st sf Q ∧
          physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivs ∧
          2 * tierCFundingStepReserve h n ≤ sf.physMemAvail)) := by
  obtain ⟨sf, hs, hret | hreserve | hoom⟩ :=
    tierCAllocatorVm_meta_grow_complete s0 inflight γ brkStart b ivs st hw hi hinflight
      hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl R hm
  · rcases hret with ⟨hpcf, hrunf, Q, hmf, hp⟩
    obtain ⟨hc, hcov, _, _, hr⟩ := tierCAllocatorMetaBrkReturnPost_resources
      h n sInit s0 sf inflight γ brkStart b ivs st Q hi hf hpeak hsum hconserve hcover hp
    exact ⟨sf, hs, Or.inl ⟨hpcf, hrunf, Q, hmf, hp, hc, hcov, hr⟩⟩
  · rcases hreserve with ⟨hpcf, hrunf, Q, hmf, hp⟩
    obtain ⟨hc, hcov, hr⟩ := tierCAllocatorMetaBrkReservePost_resources
      h n sInit s0 sf inflight γ brkStart b ivs st Q hf hpeak hsum hconserve hcover hp
    exact ⟨sf, hs, Or.inr ⟨hpcf, hrunf, Q, hmf, hp, hc, hcov, hr⟩⟩
  · have hpage := tierCAllocator_current_page_reserve h n sInit s0 b ivs
      hf hpeak hsum hconserve hcover
    simp only [tierCAllocatorMetaGrowthEntryOom, satisfies_pure_sepConj] at hoom
    obtain ⟨_, hphys, _, _, _, hshort, _⟩ := hoom.2.1
    omega

end CaseStudies.AlloyRlp.Proofs
