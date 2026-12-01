module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Every zero-init metadata entry returns with its full concrete successor.
Original reviewed resources derive the actual two-page growth and reserve
fallback obligations, preserve the exact current RW cover, and leave a full
step for the enclosing allocation. No allocator premise is used locally. -/
theorem tierCAllocatorVm_meta_uninitialized [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart) (hinit : st.ctx.initDone = 0#32)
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
  have hr := tierCAllocatorMetaLazy_resources h n sInit s0 b ivs hf hcost hcount hi.2.2.2.1
    hsum hconserve hcover hmapped
  obtain ⟨sf, hs, hpcf, hrunf, ivsf, Q, hmf, hp, hphys⟩ :=
    tierCAllocatorVm_meta_lazy_return s0 inflight γ brkStart b ivs st errno hw hi hinflight
      hbrkStart hinit hpc hrun hsp hcl hr.2.1 hr.1 R hm
  have ⟨hc, hcov⟩ := tierCAllocatorMetaInitializedPost_cover sInit s0 sf inflight γ brkStart
    b ivs st errno ivsf Q hconserve hcover hp
  exact ⟨sf, hs, hpcf, hrunf, ivsf, Q, hmf, hp, hc, hcov, Nat.le_trans hr.2.2.2 hphys⟩

end CaseStudies.AlloyRlp.Proofs
