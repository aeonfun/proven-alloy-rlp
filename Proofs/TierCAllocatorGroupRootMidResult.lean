module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedMid

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Normalize the complete funded root branch to the same current-resource
post as the recursive nested branch. Extra recursive scratch is framed and
returned; the reviewed root and byte allowances are unchanged. -/
theorem tierCAllocatorVm_group_root_result_mid [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6) (hSmall : TierCSmallClaims st)
    (hUse : s.readReg64 .x2 = st.ctx.usageByClass.getD sc 0#64)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32) (hgt : 2048 < cnt * slotStride sc + 16)
    (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hCnt : cnt = Cost.cntSel sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx19 : s.readReg64 .x19 = m) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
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
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (tierCGroupSaved sOrig ∗ stackFrame s 336 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorNestedMidPost h n sInit sOrig s inflight sc req γ brkStart b st errno Frame)
      (fun _ => ⌜False⌝) := by
  have hStack : stackFrame s 336 = stackFrame s 64 ∗ memRegion (s.sp - 336#64) 272 := by
    simp only [stackFrame]
    rw [memRegion_split (s.sp - 336#64) 272 64 (by decide)]
    rw [show s.sp - 336#64 + 272#64 = s.sp - 64#64 by bv_omega]
    exact sepConj_comm _ _
  let rest := memRegion (s.sp - 336#64) 272 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ Frame
  have hRoot := tierCAllocatorVm_group_root_complete_count h n sInit sOrig s inflight sc req cnt γ brkStart m b ivs st errno rest
    hw hi hinflight hUse hAct0 hRes hsc hReq hlo hhi hgt hprod h25 hCnt hpc hrun hsp hal
    hx0 hx4 hx6 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hcl hf hcost hcount hsum hconserve hcover hmapped
  apply SepWP.weaken_pre (P' := MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ tierCGroupSaved sOrig ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ rest)
    (Entails.of_eq (by rw [hStack]; dsimp only [rest]; ac_rfl))
  refine SepWP.mono hRoot ?_
  rintro sf Qf _ _ ⟨unmap, bounces, seq, cntf, len, mb, actB, hiF, hOk, hLen,
    hspf, hbrkf, hprocf, h0f, hlrf, hregf, hvecf, hphysf, hconsf, hdelta, hup, hno,
    hlen, hsumf, hwf, hcostf, hcountf, hreservedf, hbound, hcg, hslots, hfit, hclaim,
    hzero, h8192, hreserve, hQf⟩
  let book := tierCGroupBookkeepingSt st unmap bounces seq
  let after := tierCRootGroupSt book m mb sc (cntf - 1) (len / 4096) actB
  let cg := tierCRootGroup m mb sc (cntf - 1) (len / 4096) actB
  have hsAfter : TierCSmallClaims after := tierCSmallClaims_root hSmall m mb sc (cntf - 1) (len / 4096) actB hsc
  obtain ⟨_, hcoverf⟩ := heap_physical_post sInit s sf ivs (dynamicRootRegions after)
    hconserve hcover hup hno (by rw [hconsf]; exact hconserve.symm)
  have hmapf := heap_mappedCover_post h.staticIvs ivs (dynamicRootRegions after) s sf hmapped hno
  refine ⟨after, cg, hspf, hprocf, hvecf, h0f, hlrf, hregf, hwf, hiF, hsAfter,
    hcostf, hcountf, rfl, hreservedf, hcg, rfl, hslots, hfit, (fun _ => hclaim), ?_, ?_, ?_, ?_,
    hconsf, hcoverf, hmapf, tierCSmallClaims_profile_bytes h n hwf hiF (by omega) hsAfter hcost hcount, (by omega), (by simpa only [hi.2.2.1] using hno), (fun _ => hzero), ?_⟩
  · intro ha
    exact List.getElem_set_self (by simpa only [after, tierCRootGroupSt, List.length_set] using ha)
  · simp only [after, tierCRootGroupSt, List.length_set, book, tierCGroupBookkeepingSt]
  · intro k hk hk1 hk0
    exact List.getElem_set_ne (by omega : sc ≠ k) hk1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hActLe, _⟩ := hwf.groups_wf _ hcg
    exact (tierCRootGroupSt_claimed book m mb sc (cntf - 1) (len / 4096) actB hActLe).1
  · apply Entails.trans hQf
    rw [hStack]
    dsimp only [rest]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
