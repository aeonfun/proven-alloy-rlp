module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotStack
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEmptyMid
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotSingletonMid

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Both original classes14..19 new-group cases with arbitrary scratch, every
actual recursive branch and ABI restore/fullRET, and the uniform slot result.
The returned extra192bytes are retained for the enclosing recursion. -/
theorem tierCAllocatorVm_slot_new_mid [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 3) (hSmall : TierCSmallClaims st)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hBranch : (∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64) ∨
      ∃ g ∈ st.groups, g.sc = sc ∧ g.availMask = 0#32 ∧ g.freedMask = 0#32 ∧
        g.next = g.metaPtr ∧ (∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = g.metaPtr))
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
      (stackFrame s0 240 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memRegion (s0.sp - 432#64) 192 ∗ Frame)
      (tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno (memRegion (s0.sp - 432#64) 192 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  rw [tierCAllocator_slot_stack_open s0]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro ws
  apply SepWP.pure_elim
  intro hLen
  obtain ⟨u29, u30, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, hWords⟩ :=
    tierCAllocator_pointsToWords64_saved s0.sp ws hLen
  rw [hWords]
  let Pre := tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
    MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
    tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
    ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memRegion (s0.sp - 432#64) 192 ∗ Frame
  have hPre : ((tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
      tierCSlotSaved4 s0.sp u19 u20 u27 u28) ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memRegion (s0.sp - 432#64) 192 ∗ Frame) = Pre := by dsimp only [Pre]; ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  have hRun : SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (s0.readReg64 .lr) s0 Pre
      (fun sf Q => ∃ sg : State, sg.sp = s0.sp - 96#64 ∧ PureStatePres s0 sg ∧ sg.mem.perm = s0.mem.perm ∧
        tierCAllocatorGroupBasePost h n sInit s0 sg inflight γ brkStart b st errno sc req (memRegion (s0.sp - 432#64) 192 ∗ Frame) sf Q)
      (fun _ => ⌜False⌝) := by
    rcases hBranch with hEmpty | ⟨g, hg, hGsc, hAv0, hFr0, hNext, hHead⟩
    · exact tierCAllocatorVm_slot_empty_mid h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
        u19 u20 u27 u28 u29 u30 u21 u22 u23 u24 u25 u26 hw hi hinflight hSmall hge14 hsc hReq hEmpty
        h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
    · exact tierCAllocatorVm_slot_singleton_mid h n sInit s0 inflight sc req γ brkStart b ivs st g errno Frame
        u19 u20 u27 u28 u29 u30 u21 u22 u23 u24 u25 u26 hw hi hinflight hSmall hge14 hsc hReq
        hg hGsc hAv0 hFr0 hNext hHead h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
  refine SepWP.mono hRun ?_
  rintro sf Q _ _ ⟨sg, hspg, hpspg, hPermg, hp⟩
  exact tierCAllocatorSlotPost_of_base hspg hpspg hPermg hp

end CaseStudies.AlloyRlp.Proofs
