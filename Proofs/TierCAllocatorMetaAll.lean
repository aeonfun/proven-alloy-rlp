module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaUninitialized
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaInitialized

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Every original concrete metadata entry returns over the real machine
code, including lazy initialization, both brk results, reserve fallback and
all existing free/bump/protected-page sources. The original reviewed allowance
funds every local VM operation. The returned cover indexes the same concrete
successor; all scratch/errno/ABI resources and a full step reserve survive.
No allocator contract, initialization restriction or syscall-success premise. -/
theorem tierCAllocatorVm_meta_all [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (R : SepProp)
    (hm : s0.mem ⊨ (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗ R) :
    ∃ sf, Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sf ∧
      sf.pc = s0.readReg64 .lr ∧ sf.status = .Running ∧
      ∃ (ivsf : List (BitVec 64 × Nat)) (Q : SepProp), sf.mem ⊨ Q ∗ R ∧
        tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  rcases hw.initDone_wf with hzero | hone
  · exact tierCAllocatorVm_meta_uninitialized h n sInit s0 inflight γ brkStart b ivs st errno
      hw hi hinflight hbrkStart hzero hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped R hm
  · exact tierCAllocatorVm_meta_initialized h n sInit s0 inflight γ brkStart b ivs st errno
      hw hi hinflight hbrkStart hone hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped R hm

end CaseStudies.AlloyRlp.Proofs
