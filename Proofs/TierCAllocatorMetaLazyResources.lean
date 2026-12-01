module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyFootprint
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyGrowEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Original reviewed resources and actual current prefix invariants fund
the real lazy two-page brk growth, its fallback reserve and a remaining full
step after the net one-page metadata debit. No independent physical reserve
or VA gap is assumed at the exported boundary. -/
theorem tierCAllocatorMetaLazy_resources (h : HeapContext) (n : TierCFundingProfile)
    (sInit current : State) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw current = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem current.mem ivs)
    (hmapped : ∀ a, (current.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a) :
    8192 ≤ current.physMemAvail ∧ MallocngHasGap current.mem 8192 ∧
    tierCFundingStepReserve h n ≤ current.physMemAvail - 8192 ∧
    tierCFundingStepReserve h n ≤ current.physMemAvail - 4096 := by
  have hstep : 8192 ≤ tierCFundingStepReserve h n := by
    unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
    omega
  have hres := tierCAllocator_current_step_reserve h n sInit current b ivs
    hf hcost hsum hconserve hcover
  refine ⟨by omega, ?_, by omega, by omega⟩
  exact tierCAllocator_current_gap h n sInit current b ivs 8192 hf hcost hcount hlen
    hsum hmapped (by decide) (by decide) hstep

/-- Original uninitialized entry through actual complete secret setup/query/
growing SVC, with genuine physical OOM excluded solely by the unchanged
reviewed initial allowance and current execution invariants. Ordinary kernel
rejection is retained with full pending ownership and actual SVC witnesses.
The VA-gap obligation for its proved fallback is derived at the same boundary. -/
theorem tierCAllocatorVm_meta_lazy_grow_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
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
      MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    MallocngHasGap s0.mem 8192 ∧
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 468#64) s0
      (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (tierCAllocatorMetaLazyGrowEntryPost s0 γ st) := by
  have hr := tierCAllocatorMetaLazy_resources h n sInit s0 b ivs hf hcost hcount hi.2.2.2.1
    hsum hconserve hcover hmapped
  exact ⟨hr.2.1, tierCAllocatorVm_meta_lazy_grow_from_entry_total s0 inflight γ brkStart
    b.liveCost b.peakCost st hw hbrkStart hinit hpc hrun hsp hcl hr.1⟩

end CaseStudies.AlloyRlp.Proofs
