module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootCompleteCount
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Base of the actual decreasing-depth group recursion. Every real count-one
adjustment and root/nested decision from +820 is covered. Classes at least 20
cannot reach the nested branch, as proved by the actual request geometry;
the funded root branch executes through mmap/publication/absorption/fullRET.
This is an internal induction case, not a public input restriction. -/
theorem tierCAllocatorVm_group_base_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (F : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6)
    (hUse : s.readReg64 .x2 = st.ctx.usageByClass.getD sc 0#64)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hge : 20 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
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
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
       tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F)
      (fun sf Q => ∃ unmap bounces seq cntf len mb actB,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        let after := tierCRootGroupSt st1 m mb sc (cntf - 1) (len / 4096) actB
        let cg := tierCRootGroup m mb sc (cntf - 1) (len / 4096) actB
        MallocngCountIvsWF b (dynamicRootRegions after) after ∧
        (RootMmapParamsOk sc cntf len ∧ len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
        sf.sp = sOrig.sp ∧ sf.brk = s.brk ∧ MallocngProcPreserved s sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
        (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
          sf.readReg64 r = sOrig.readReg64 r) ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.physMemAvail = s.physMemAvail - len ∧ physPlusRw sf = physPlusRw sInit ∧
        MallocngMappedDelta 1 len s.mem sf.mem ∧ HeapRwUpgrade s.mem sf.mem ivs ∧
        MallocngNoOrphanMappings ivs (dynamicRootRegions after) s.mem sf.mem ∧
        (dynamicRootRegions after).length = ivs.length + 1 ∧
        ((dynamicRootRegions after).map Prod.snd).sum = (ivs.map Prod.snd).sum + len ∧
        MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
        totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
        after.reservedMetas = st.reservedMetas.tail ∧
        (∀ U, (s.readReg64 .x2).toNat ≤ U → Cost.GroupsGrpBound U st.groups →
          Cost.GroupsGrpBound U after.groups) ∧
        cg ∈ after.groups ∧ 0 < cg.slots.length ∧
        req + 4 ≤ cg.stride ∧ cg.slots[0]'(by simp [cg, tierCRootGroup, newGroupSlots]) = .claimed ∧
        (∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
        8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
        (Q ⊢ tierCGroupSaved sOrig ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
          stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)))
      (fun _ => ⌜False⌝) := by
  let P := MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ tierCGroupSaved sOrig ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ F
  refine tierCAllocatorVm_group_count_dispatch (sOrig.readReg64 .lr) s sc cnt P
    hsc hlo hhi hprod h25 hsm hc1 hpc hrun hx20 hx24 hx4 ?_ ?_
  · intro cnt' sn _ _ _ _ _ _ _ hv _ _ _ _
    have ⟨h19, _⟩ := nestedParentSc_spec hsc hv
    omega
  · intro cnt' sr hpcr hrunr hspr halr hpspr hmemr hphysr hBump hloR hhiR hgtR hprodR h25R
      h0r h6r h20r _ hrr
    have hreg : ∀ r ∈ [.x2, .x4, .x19, .x21, .x22, .x23, .x24, .x25, .x27],
        sr.readReg64 r = s.readReg64 r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hrr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2r := hreg .x2 (by simp)
    have hCntR : cnt' = Cost.cntSel sc (sr.readReg64 .x2).toNat := by
      rw [hBump, hRaw, Cost.cntSel, h2r]
    have hwR : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sr.brk b.liveCost b.peakCost st :=
      hpspr.2.1.symm ▸ hw
    have hclR : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sr.mem := by rw [hmemr]; exact hcl
    have hconserveR : physPlusRw sr = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢
      rw [hmemr, hphysr]; exact hconserve
    have hcoverR : HeapRwCover sInit.mem sr.mem ivs := by rw [hmemr]; exact hcover
    have hmappedR : ∀ a, (sr.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
      rw [hmemr]; exact hmapped
    have hRoot := tierCAllocatorVm_group_root_complete_count h n sInit sOrig sr inflight sc req cnt' γ brkStart m b ivs st errno F
      hwR hi hinflight (h2r.trans hUse) hAct0 hRes hsc hReq hloR hhiR hgtR hprodR h25R hCntR hpcr hrunr
      (hspr.trans hsp) (halr.trans hal) h0r ((hreg .x4 (by simp)).trans hx4) h6r
      ((hreg .x19 (by simp)).trans hx19) h20r ((hreg .x21 (by simp)).trans hx21)
      ((hreg .x22 (by simp)).trans hx22) ((hreg .x23 (by simp)).trans hx23)
      ((hreg .x24 (by simp)).trans hx24) ((hreg .x25 (by simp)).trans hx25)
      ((hreg .x27 (by simp)).trans hx27) hclR hf hcost hcount hsum hconserveR hcoverR hmappedR
    conv at hRoot =>
      arg 4
      simp only [stackFrame, hspr, hpspr.2.1, hpspr.1.2.2.1]
    refine SepWP.weaken_pre (Entails.of_eq (by rfl)) (SepWP.mono hRoot ?_)
    rintro sf Q _ _ ⟨unmap, bounces, seq, cntf, len, mb, actB, hiF,
      hOk, hLen, hspf, hbrkf, hprocf, h0f, hlrf, hregsf, hvecf, hphysf, hconsf,
      hdelta, hup, hno, hlen, hsumf, hWF, htail⟩
    refine ⟨unmap, bounces, seq, cntf, len, mb, actB, hiF, hOk, ?_, hspf,
      hbrkf.trans hpspr.2.1, MallocngProcPreserved.trans hpspr.1 hprocf, h0f, hlrf, hregsf,
      hvecf.trans hpspr.2.2, ?_, hconsf, ?_, ?_, ?_, hlen, hsumf, hWF, ?_⟩
    · simpa only [h2r] using hLen
    · rw [hphysr] at hphysf; exact hphysf
    · simpa only [hmemr] using hdelta
    · simpa only [hmemr] using hup
    · simpa only [hmemr] using hno
    · simpa only [stackFrame, hspr, hpspr.1.2.2.1, h2r] using htail

end CaseStudies.AlloyRlp.Proofs
