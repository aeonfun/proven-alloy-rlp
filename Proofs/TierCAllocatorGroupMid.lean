module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootMidResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Pure dispatch instructions retain the exact caller resources and ABI
part of the uniform concrete group result. -/
theorem tierCAllocatorNestedMidPost_transport [RlpTierCHeapPlaced]
    {h : HeapContext} {n : TierCFundingProfile} {sInit sOrig s sr sf : State} {inflight sc req : Nat}
    {γ : GhostName} {brkStart : BitVec 64} {b : MallocngBudget} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp}
    (hsp : sr.sp = s.sp) (hpsp : PureStatePres s sr) (hMem : sr.mem = s.mem)
    (hp : tierCAllocatorNestedMidPost h n sInit sOrig sr inflight sc req γ brkStart b st errno Frame sf Q) :
    tierCAllocatorNestedMidPost h n sInit sOrig s inflight sc req γ brkStart b st errno Frame sf Q := by
  rcases hp with ⟨after, cg, hSpF, hProcF, hVecF, htail⟩
  refine ⟨after, cg, hSpF, MallocngProcPreserved.trans hpsp.1 hProcF, hVecF.trans hpsp.2.2, ?_⟩
  simpa only [stackFrame, hsp, hpsp.1.2.2.1, hMem] using htail

/-- Every original count-one adjustment and root/nested decision for classes14..19
through full return, with the actual parent body and no allocation-success
premise. This is a proved decreasing-depth case of the machine recursion. -/
theorem tierCAllocatorVm_group_mid_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 4) (hSmall : TierCSmallClaims st)
    (hUse : s.readReg64 .x2 = st.ctx.usageByClass.getD sc 0#64)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hc1 : cnt = 1 → 9 ≤ sc)
    (hRaw : cnt = Cost.cntRaw sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupRoutePl26.base + 820#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hbrkStart : s.brkStart = brkStart)
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (tierCGroupSaved sOrig ∗ stackFrame s 336 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorNestedMidPost h n sInit sOrig s inflight sc req γ brkStart b st errno Frame)
      (fun _ => ⌜False⌝) := by
  let P := tierCGroupSaved sOrig ∗ stackFrame s 336 ∗
    MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame
  refine tierCAllocatorVm_group_count_dispatch (sOrig.readReg64 .lr) s sc cnt P
    hsc hlo hhi hprod h25 hsm hc1 hpc hrun hx20 hx24 hx4 ?_ ?_
  · intro cnt' sn hpcn hrunn hspn haln hpspn hmemn hphysn hv h0n h20n h28n hrn
    have hreg : ∀ r ∈ [.x19, .x21, .x22, .x23, .x24, .x26], sn.readReg64 r = s.readReg64 r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hrn _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hwN : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sn.brk b.liveCost b.peakCost st := hpspn.2.1.symm ▸ hw
    have hConserveN : physPlusRw sn = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢; rw [hmemn, hphysn]; exact hconserve
    have hn := tierCAllocatorVm_group_nested_mid h n sInit sOrig sn inflight sc cnt' req γ brkStart m b ivs st errno Frame
      hwN hi hinflight hSmall hge14 hsc hReq hv hAct0 hRes hpcn hrunn (hspn.trans hsp) (haln.trans hal)
      (hpspn.1.2.2.2.1.trans hbrkStart) h0n ((hreg .x26 (by simp)).trans hx26)
      ((hreg .x19 (by simp)).trans hx19) h20n ((hreg .x21 (by simp)).trans hx21)
      ((hreg .x22 (by simp)).trans hx22) ((hreg .x23 (by simp)).trans hx23)
      ((hreg .x24 (by simp)).trans hx24) h28n (by rw [hmemn]; exact hcl)
      hf hcost hcount hsum hConserveN (by rw [hmemn]; exact hcover) (by rw [hmemn]; exact hmapped)
    have hclN : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sn.mem := by rw [hmemn]; exact hcl
    have hn' := SepWP.of_sameHooks
      (P := tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none))
      (Q := tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
      (by intro pc; simp only [tierCGroupRoutePC26, tierCGroupNestedPC26, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclN 26 (by decide)).of_base_code rfl rfl) hn
    conv at hn' => arg 4; simp only [stackFrame, hspn, hpspn.2.1, hpspn.1.2.2.1]
    exact SepWP.mono hn' (fun _ _ _ _ hp => tierCAllocatorNestedMidPost_transport hspn hpspn hmemn hp)
  · intro cnt' sr hpcr hrunr hspr halr hpspr hmemr hphysr hBump hloR hhiR hgtR hprodR h25R
      h0r h6r h20r _ hrr
    have hreg : ∀ r ∈ [.x2, .x4, .x19, .x21, .x22, .x23, .x24, .x25, .x27],
        sr.readReg64 r = s.readReg64 r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hrr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2r := hreg .x2 (by simp)
    have hCntR : cnt' = Cost.cntSel sc (sr.readReg64 .x2).toNat := by rw [hBump, hRaw, Cost.cntSel, h2r]
    have hwR : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sr.brk b.liveCost b.peakCost st := hpspr.2.1.symm ▸ hw
    have hConserveR : physPlusRw sr = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢; rw [hmemr, hphysr]; exact hconserve
    have hr := tierCAllocatorVm_group_root_result_mid h n sInit sOrig sr inflight sc req cnt' γ brkStart m b ivs st errno Frame
      hwR hi (by omega) hSmall (h2r.trans hUse) hAct0 hRes hsc hReq hloR hhiR hgtR hprodR h25R hCntR hpcr hrunr
      (hspr.trans hsp) (halr.trans hal) h0r ((hreg .x4 (by simp)).trans hx4) h6r
      ((hreg .x19 (by simp)).trans hx19) h20r ((hreg .x21 (by simp)).trans hx21)
      ((hreg .x22 (by simp)).trans hx22) ((hreg .x23 (by simp)).trans hx23)
      ((hreg .x24 (by simp)).trans hx24) ((hreg .x25 (by simp)).trans hx25)
      ((hreg .x27 (by simp)).trans hx27) (by rw [hmemr]; exact hcl) hf hcost hcount hsum
      hConserveR (by rw [hmemr]; exact hcover) (by rw [hmemr]; exact hmapped)
    have hclR : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sr.mem := by rw [hmemr]; exact hcl
    have hr' := SepWP.of_sameHooks
      (P := tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none))
      (Q := tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (by intro pc; simp only [tierCGroupRoutePC26, tierCGroupBouncePC26, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclR 26 (by decide)).of_base_code rfl rfl) hr
    conv at hr' => arg 4; simp only [stackFrame, hspr, hpspr.2.1, hpspr.1.2.2.1]
    exact SepWP.mono hr' (fun _ _ _ _ hp => tierCAllocatorNestedMidPost_transport hspr hpspr hmemr hp)

end CaseStudies.AlloyRlp.Proofs
