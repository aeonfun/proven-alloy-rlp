module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupParentMid
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Result of the real recursive nested branch. Its pending metadata is
consumed, the actual parent claim is absorbed, and one child claim remains.
The recursive scratch is returned along with the original saved words. -/
def tierCAllocatorNestedMidPost [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State) (inflight sc req : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp) (sf : State) (Q : SepProp) : Prop :=
  ∃ after : MallocngSt, ∃ cg : GroupDesc,
    sf.sp = sOrig.sp ∧ MallocngProcPreserved s sf ∧
    calleeSavedVRegs sf = calleeSavedVRegs s ∧
    sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
    (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
      sf.readReg64 r = sOrig.readReg64 r) ∧
    MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
    MallocngCountIvsWF b (dynamicRootRegions after) after ∧ TierCSmallClaims after ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
    after.liveMap = st.liveMap ∧ after.reservedMetas = st.reservedMetas.tail ∧
    cg ∈ after.groups ∧ cg.sc = sc ∧ 0 < cg.slots.length ∧ req + 4 ≤ cg.stride ∧
    (∀ hi : 0 < cg.slots.length, cg.slots[0]'hi = .claimed) ∧
    (∀ ha : sc < after.ctx.active.length, after.ctx.active[sc]'ha = cg.metaPtr) ∧
    after.ctx.active.length = st.ctx.active.length ∧
    (∀ k, k < sc → ∀ hk1 : k < after.ctx.active.length, ∀ hk0 : k < st.ctx.active.length,
      after.ctx.active[k]'hk1 = st.ctx.active[k]'hk0) ∧
    totalClaimedSlots after = totalClaimedSlots st + 1 ∧
    physPlusRw sf = physPlusRw sInit ∧
    HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) ∧
    (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ dynamicRootRegions after) a) ∧
    ((dynamicRootRegions after).map Prod.snd).sum ≤ tierCFundingFootprint h n ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
    MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions after) s.mem sf.mem ∧
    (cg.isMmapped = true → ∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
    (Q ⊢ tierCGroupSaved sOrig ∗ stackFrame s 336 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- Execute the actual classes14..19 recursive parent call, then every parent load,
nested enframe/store/zero-loop/publication and original full return. All
parent-pointer, active-class, claim and current-resource facts are derived
from the complete real parent body, with no parent-success premise. -/
theorem tierCAllocatorVm_group_nested_mid [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State) (inflight sc cnt req : Nat)
    (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 4) (hSmall : TierCSmallClaims st)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hv : ValidNestedCnt sc cnt)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hpc : s.pc = tierCGroupNestedPl26.base + 1636#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true) (hbrkStart : s.brkStart = brkStart)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses)
    (hx19 : s.readReg64 .x19 = m) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (tierCGroupSaved sOrig ∗ stackFrame s 336 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorNestedMidPost h n sInit sOrig s inflight sc req γ brkStart b st errno Frame)
      (fun _ => ⌜False⌝) := by
  let parentFrame := tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ Frame
  have hParent := tierCAllocatorVm_group_parent_mid h n sInit s inflight sc cnt γ brkStart b ivs st errno parentFrame
    hw hi hinflight hSmall hge14 hsc hv hpc hrun hal hbrkStart hx0 hx26 hcl hf hcost hcount hsum hconserve hcover hmapped
  apply SepWP.weaken_pre (P' := stackFrame s 336 ∗
    MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ parentFrame)
    (Entails.of_eq (by dsimp only [parentFrame]; ac_rfl))
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupNestedPl26.base + 1772#64) hcl
  refine SepWP.seq hParent ?_
  rintro sr Qr hpcr hrunr ⟨sCall, hPrepared, parent, pg, pIdx, hspr, hCS, hProc, hlrr, h0r,
    hwr, hir, hSmallR, hCostR, hCountR, hLiveR, hResR, hLenR, hLowerR, hClR,
    hpg, hPgSc, hIdx32, ⟨hIdx, hClaim⟩, hFitR, hActiveR, hConserveR, hCoverR, hMappedR, hBytesR, _, hNoR, _hZeroR, hQr⟩
  rcases hPrepared with ⟨hPsc, hGt, hFit, hDepth, hSpCall, hAlCall, hPureCall, hMemCall,
    hPhysCall, h0Call, h1Call, h25Call, hLrCall, hRegsCall⟩
  apply SepWP.done hpcr hrunr
  intro hclr
  have hRegs : ∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x26, .x28], sr.readReg64 r = s.readReg64 r := by
    intro r hr
    have hSaved : sr.readReg64 r = sCall.readReg64 r := by
      rcases hCS with ⟨h19r, h20r, h21r, h22r, h23r, h24r, h25r, h26r, h27r, h28r, h29r, hVr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    apply hSaved.trans
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hRegsCall _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  have h25r : sr.readReg32 .x25 = BitVec.ofNat 32 (sizeToClassUnits (cnt * sizeClass sc)) := by
    rw [State.readReg32, hCS.2.2.2.2.2.2.1]
    exact h25Call
  have h0r32 : sr.readReg32 .x0 = BitVec.ofNat 32 pIdx := by rw [State.readReg32, h0r]; bv_omega
  have hActR : ∀ ha : sc < parent.ctx.active.length, parent.ctx.active[sc]'ha = 0#64 := by
    intro ha
    rw [hLowerR sc hGt ha (by omega)]
    exact hAct0 _
  have hResParent : parent.reservedMetas = m :: parent.reservedMetas.tail := by rw [hResR]; exact hRes
  have hSpR : sr.sp = sOrig.sp - 96#64 := hspr.trans (hSpCall.trans hsp)
  have hAlR : sr.spAligned = true := by simpa only [State.spAligned, hSpR, ← hsp] using hal
  let rest := stackFrame s 336 ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
    ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame
  have hSuffix := tierCAllocatorVm_group_nested_resources sInit sOrig sr h.staticIvs inflight sc cnt req
    (sizeToClassUnits (cnt * sizeClass sc)) pIdx γ brkStart m b (dynamicRootRegions parent) parent pg rest
    hwr hir (by omega) hReq hv rfl hpg hIdx hClaim hPgSc hActR hResParent hActiveR hpcr hrunr hSpR hAlR
    h0r32 h25r ((hRegs .x26 (by simp)).trans hx26) ((hRegs .x19 (by simp)).trans hx19)
    ((hRegs .x20 (by simp)).trans hx20) ((hRegs .x21 (by simp)).trans hx21)
    ((hRegs .x22 (by simp)).trans hx22) ((hRegs .x23 (by simp)).trans hx23)
    ((hRegs .x24 (by simp)).trans hx24) ((hRegs .x28 (by simp)).trans hx28)
    hConserveR hCoverR hMappedR
  have hSuffix' := SepWP.of_sameHooks
    (P := tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
    (Q := tierCGroupNestedLoadPC26.rebase tierCGroupNestedLoadPl26.base (fun _ => none))
    (by intro pc; simp only [tierCGroupNestedPC26, tierCGroupNestedLoadPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclr 26 (by decide)).of_base_code rfl rfl) hSuffix
  refine SepWP.weaken_pre (Entails.trans hQr ?_) (SepWP.mono hSuffix' ?_)
  · dsimp only [parentFrame, rest, tierCGroupSaved]
    simp only [stackFrame, hSpCall, hPureCall.1.2.2.1]
    sep_entail
  · rintro sf Qf _ _ ⟨off, bs, actB, hConserveF, hCoverF, hMappedF, hDelta, hUpgrade, hOrphan,
      hMono, hMeta, hLenF, hLowerF, hAct, hOff, hBytes, hSpF, hPureF, hPermF, hPhysF,
      h0F, hLrF, hRegsF, hwf, hif, hRoots, hClF, hCostF, hCountF, hLiveF, hResF,
      hcg, hSlots, hFitF, hClaimF, hQf⟩
    let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    let slotBs := replaceSlice bs (16 * off + 4) (unpack64 m ++ [actB])
    let after := tierCNestedGroupSt parent m mb sc (cnt - 1) pIdx pg actB slotBs
    let cg := tierCNestedGroup m mb sc (cnt - 1) pg actB
    have hSmallF : TierCSmallClaims after := tierCSmallClaims_nested hSmallR m mb sc (cnt - 1) pIdx pg actB slotBs hpg (by omega)
    have hByteF := tierCSmallClaims_profile_bytes h n hwf hif (by omega) hSmallF hcost hcount
    have hReserve := tierCAllocator_current_step_reserve h n sInit sf b (dynamicRootRegions after)
      hf hcost hByteF hConserveF hCoverF
    refine ⟨after, cg, hSpF, MallocngProcPreserved.trans
      (MallocngProcPreserved.trans hPureCall.1 hProc) hPureF.1,
      hPureF.2.2.trans (hCS.2.2.2.2.2.2.2.2.2.2.2.trans hPureCall.2.2),
      h0F, hLrF, hRegsF, hwf, hif, hSmallF, hCostF.trans hCostR, hCountF.trans hCountR,
      hLiveF.trans hLiveR, (by rw [hResF, hResR]), hcg, rfl, hSlots, hFitF, (fun _ => hClaimF),
      ?_, hLenF.trans hLenR, ?_, hClF.trans hClR, hConserveF, hCoverF, hMappedF, hByteF, (by omega),
      tierCAllocator_noOrphan_trans (by simpa only [hMemCall] using hNoR) hOrphan, ?_, ?_⟩
    · intro ha
      have hSet : sc < (parent.ctx.active.set sc m).length := ha
      exact List.getElem_set_self (by simpa only [List.length_set] using hSet)
    · intro k hk hk1 hk0
      exact (hLowerF k hk hk1 (by omega)).trans (hLowerR k (by omega) (by omega) hk0)
    · intro hMm
      simp [cg, tierCNestedGroup, GroupDesc.isMmapped] at hMm
      omega
    · apply Entails.trans hQf
      dsimp only [rest, tierCGroupSaved]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
