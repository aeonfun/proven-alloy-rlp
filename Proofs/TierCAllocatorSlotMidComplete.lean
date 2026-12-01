module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotMidResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original alloc_slot body for the all classes at least14:
all null/available/reuse/singleton heads, all metadata and root/nested branches,
the actual complete parent body and original full return. All432bytes of
arbitrary scratch, exact ABI and reviewed current resources are retained.
The lower class bound is an internal recursion case, with no allocator/success premise. -/
theorem tierCAllocatorVm_slot_mid_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 3) (hSmall : TierCSmallClaims st)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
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
      (stackFrame s0 432 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorSlotPostSized h n sInit s0 inflight sc req γ brkStart b st errno Frame 432)
      (fun _ => ⌜False⌝) := by
  let FrameDeep := memRegion (s0.sp - 432#64) 192 ∗ Frame
  have hBody : SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 240 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ FrameDeep)
      (tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno FrameDeep)
      (fun _ => ⌜False⌝) := by
    have ha : sc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc
    by_cases hHead0 : st.ctx.active[sc]'ha = 0#64
    · exact tierCAllocatorVm_slot_new_mid h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
        hw hi hinflight hSmall hge14 hsc hReq (Or.inl (fun _ => hHead0)) h0 h1 hbrkStart hpc hrun hal
        hcl hf hcost hcount hsum hconserve hcover hmapped
    · obtain ⟨g, hg, hGsc, hHead⟩ := tierCAllocator_slot_head hw hsc hHead0
      by_cases hAv : g.availMask = 0#32
      · by_cases hReuse : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr
        · exact tierCAllocatorVm_slot_reuse_result h n sInit s0 inflight sc req γ brkStart b ivs st g errno FrameDeep
            hw hi (by omega) hSmall hsc hReq hg hGsc hAv hReuse hHead h0 h1 hbrkStart hpc hrun hal
            hcl hf hcost hcount hsum hconserve hcover hmapped
        · have hFr : g.freedMask = 0#32 := Classical.byContradiction (fun h => hReuse (Or.inl h))
          have hNext : g.next = g.metaPtr := Classical.byContradiction (fun h => hReuse (Or.inr h))
          exact tierCAllocatorVm_slot_new_mid h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
            hw hi hinflight hSmall hge14 hsc hReq (Or.inr ⟨g, hg, hGsc, hAv, hFr, hNext, hHead⟩)
            h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
      · exact tierCAllocatorVm_slot_fast_result h n sInit s0 inflight sc req γ brkStart b ivs st g errno FrameDeep
          hw hi (by omega) hSmall hsc hReq hg hGsc hAv hHead h0 h1 hbrkStart hpc hrun hal
          hcl hf hcost hcount hsum hconserve hcover hmapped
  rw [tierCAllocator_slot_stack432]
  refine SepWP.weaken_pre (Entails.of_eq (by dsimp only [FrameDeep]; ac_rfl)) (SepWP.mono hBody ?_)
  intro sf Q _ _ hp
  exact tierCAllocatorSlotPostSized_of_extra192 hp

end CaseStudies.AlloyRlp.Proofs
