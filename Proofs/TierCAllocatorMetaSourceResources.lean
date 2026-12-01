module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSources
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCurrentReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The concrete metadata source post propagates the original physical/RW
invariant using its actual no-orphan transition. Exact current footprints
ensure that original reviewed resources fund the next call as well. -/
theorem tierCAllocatorMetaSourcePost_reserve [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (Q : SepProp)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hp : tierCAllocatorMetaSourcePost s0 inflight γ brkStart b ivs st sf Q) :
    ∃ ivsf : List (BitVec 64 × Nat),
      physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
      ivsf.length = ivs.length ∧ (ivsf.map Prod.snd).sum = (ivs.map Prod.snd).sum ∧
      2 * tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  obtain ⟨after, ivsf, _hstable, hcount, hgroups, hlive, hreserved, hlen, hsize,
    hsp, hcs, hproc, hbrk, hconservef, _hdebit, hup, hno, he⟩ := hp
  obtain ⟨hc, hcov⟩ := heap_physical_post sInit s0 sf ivs ivsf
    hconserve hcover hup hno hconservef
  refine ⟨ivsf, hc, hcov, hlen, hsize, ?_⟩
  exact tierCAllocator_current_step_reserve h n sInit sf b ivsf hf hpeak
    (by rw [hsize]; exact hsum) hc hcov

/-- Actual initialized metadata allocation from any existing source, with
its page reserve derived from the unchanged reviewed initial allowance and
actual current prefix invariants. The same invariants and two step reserves
are returned for the following allocator work. These are internal execution
obligations, not new preconditions of an item17 export. -/
theorem tierCAllocatorVm_meta_sources_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hinit : st.ctx.initDone = 1#32)
    (hsource : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64 ∨
      st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => tierCAllocatorMetaSourcePost s0 inflight γ brkStart b ivs st sf Q ∧
        ∃ ivsf : List (BitVec 64 × Nat),
          physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
          ivsf.length = ivs.length ∧ (ivsf.map Prod.snd).sum = (ivs.map Prod.snd).sum ∧
          2 * tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  have hpage := tierCAllocator_current_page_reserve h n sInit s0 b ivs
    hf hpeak hsum hconserve hcover
  refine SepWP.mono
    (tierCAllocatorVm_meta_sources s0 inflight γ brkStart b ivs st hw hi hinflight hinit
      hsource hpc hrun hsp hcl hpage) ?_ (by wp_close_oom_default)
  intro sf Q _ _ hp
  exact ⟨hp, tierCAllocatorMetaSourcePost_reserve h n sInit s0 sf inflight γ brkStart
    b ivs st Q hf hpeak hsum hconserve hcover hp⟩

end CaseStudies.AlloyRlp.Proofs
