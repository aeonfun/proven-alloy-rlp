module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlot19Complete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Complete original slot body for every class at least19, with a uniform
336byte arbitrary scratch frame. This is a proved parent-body family, not an
assumed recursive call or allocator success contract. -/
theorem tierCAllocatorVm_slot_ge19_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 4) (hSmall : TierCSmallClaims st)
    (hge : 19 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 336 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorSlotPostSized h n sInit s0 inflight sc req γ brkStart b st errno Frame 336)
      (fun _ => ⌜False⌝) := by
  by_cases h20 : 20 ≤ sc
  · let FrameDeep := memRegion (s0.sp - 336#64) 96 ∗ Frame
    have hb := tierCAllocatorVm_slot_base_complete h n sInit s0 inflight sc req γ brkStart b ivs st errno FrameDeep
      hw hi (by omega) hSmall h20 hsc hReq h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
    rw [tierCAllocator_slot_stack336]
    refine SepWP.weaken_pre (Entails.of_eq (by dsimp only [FrameDeep]; ac_rfl)) (SepWP.mono hb ?_)
    intro sf Q _ _ hp
    exact tierCAllocatorSlotPostSized_of_extra96 hp
  · exact tierCAllocatorVm_slot19_complete h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
      hw hi hinflight hSmall (by omega) hsc hReq h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped

end CaseStudies.AlloyRlp.Proofs
