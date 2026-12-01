module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupClass19

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Additional scratch below the original144byte metadata frame. It is
framed across metadata execution and used by the actual recursive body. -/
def tierCGroupDeepScratch (s : State) : SepProp := memRegion (s.sp - 240#64) 96

/-- Exact decomposition of the deeper recursive scratch at original group
entry. No initial scratch values are specified. -/
theorem tierCGroupDeepScratch_split (s : State) :
    stackFrame s 240 = stackFrame s 144 ∗ tierCGroupDeepScratch s := by
  simp only [stackFrame, tierCGroupDeepScratch]
  rw [memRegion_split (s.sp - 240#64) 96 144 (by decide)]
  rw [show s.sp - 240#64 + 96#64 = s.sp - 144#64 by bv_omega]
  exact sepConj_comm _ _

/-- Join the actual original metadata/count prefix with complete class19
root/nested dispatch. Deeper scratch is preserved by metadata then supplied
to the real recursive body; every returned resource is reassembled. -/
theorem tierCAllocatorVm_group_counted19 [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s0 prepared sm s : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs ivsf : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (sc req : Nat) (Qmeta Frame Q : SepProp)
    (hInitial : ivs = dynamicRootRegions st)
    (hp : TierCAllocatorGroupPreparedState s0 prepared)
    (hm : tierCAllocatorMetaInitializedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      inflight γ brkStart b ivs st errno ivsf sm Qmeta)
    (hc : tierCAllocatorGroupCountedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      sm inflight γ brkStart b ivsf st errno
      (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig ∗ tierCGroupDeepScratch s0 ∗ Frame)
      sc (st.ctx.usageByClass.getD sc 0#64) s Q)
    (hinflight : inflight ≤ 4) (hSmall : TierCSmallClaims st)
    (h19sc : sc = 19) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hsp : s0.sp = sOrig.sp - 96#64) (h19 : s0.readReg64 .x19 = sOrig.readReg64 .x19)
    (h20 : s0.readReg64 .x20 = sOrig.readReg64 .x20)
    (h27 : s0.readReg64 .x27 = sOrig.readReg64 .x27)
    (h28 : s0.readReg64 .x28 = sOrig.readReg64 .x28)
    (hbrkStart : s0.brkStart = brkStart)
    (h25 : s0.readReg64 .x25 = BitVec.ofNat 64 req)
    (hpc : s.pc = tierCGroupRoutePl26.base + 820#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivsf)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) :
    SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s Q
      (tierCAllocatorGroupBasePost h n sInit sOrig s0 inflight γ brkStart b st errno sc req (tierCGroupDeepScratch s0 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hTrace := tierCAllocatorGroupCountedPost_noOrphan hp hm hc
  have hstate := tierCAllocatorGroupCountedPost_state hp hm hc
  rcases hc with ⟨mid, cnt, hStable, hIvs, hMeta, hGroups, hLive, hRes, hw, hi, hSmallMid,
    hlo, hhi, hprod, h25cnt, hsm, hc1, hraw, hspc, halc, hpsp, hmem, hphys,
    hx19, hx2, hx4, hx20, hx21, hx23, hx22, hx24, hx27, hRegs, hQ⟩
  obtain ⟨hsMid, _⟩ := hSmallMid hSmall
  have hsum := tierCSmallClaims_profile_bytes h n hw hi (by omega) hsMid hcost hcount
  rw [← hi.2.2.1] at hsum
  have hUse : s.readReg64 .x2 = mid.ctx.usageByClass.getD sc 0#64 := by rw [hx2, hStable.usageByClass]
  have hActive : ∀ ha : sc < mid.ctx.active.length, mid.ctx.active[sc]'ha = 0#64 := by
    intro ha
    simpa only [hStable.active] using hAct0 (by simpa only [hStable.active] using ha)
  have hReserved : mid.reservedMetas = sm.readReg64 .x0 :: mid.reservedMetas.tail := by rw [hRes]; rfl
  have hPre : Q ⊢ tierCGroupSaved sOrig ∗ stackFrame s 240 ∗
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost mid ∗
      ((sm.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame := by
    rw [hQ]
    have hEntrySp : prepared.sp = s0.sp := hp.1
    have hEntryT : prepared.tpidrEl0 = s0.tpidrEl0 := hp.2.1.2.2.1
    have hT : s.tpidrEl0 = s0.tpidrEl0 := hstate.2.1.2.2.1
    change (MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost mid ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      stackFrame prepared 144 ∗ ((sm.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
      ((prepared.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ _) ⊢ _
    rw [show stackFrame prepared 144 = stackFrame s0 144 by simp only [stackFrame, hEntrySp], hEntryT, hT]
    have hSave := tierCGroupSaved_join sOrig s0 hsp h19 h20 h27 h28
    have he : (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig ∗ tierCGroupDeepScratch s0 ∗ Frame) =
        (tierCGroupSaved sOrig ∗ tierCGroupDeepScratch s0 ∗ Frame) := by rw [← sepConj_assoc, hSave]
    rw [he, tierCGroupDeepScratch_split]
    simp only [stackFrame, tierCGroupDeepScratch, hstate.1]
    sep_entail
  apply SepWP.weaken_pre hPre
  refine SepWP.mono (tierCAllocatorVm_group_class19_complete h n sInit sOrig s (inflight + 1) sc req cnt γ brkStart
    (sm.readReg64 .x0) b ivsf mid errno Frame hw hi (by omega) hsMid hUse hActive hReserved
    h19sc hsc hReq hlo hhi hprod h25cnt hsm hc1 (by rw [hx2]; exact hraw) hpc hrun (hstate.1.trans hsp) hal hx4 hx19
    hx20 hx21 hx22 hx23 hx24 (hstate.2.2.2.1.trans h25)
    (hstate.2.1.2.2.2.1.trans hbrkStart)
    hstate.2.2.2.2 hx27 hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Qf _ _ ⟨after, cg, hspf, hprocf, hvecf, h0f, hlrf, hregf, hwf, hiF, hsAfter,
    hcostf, hcountf, hLiveF, hreservedf, hcg, hcgsc, hslots, hfit, hclaim, hActiveF,
    hLenF, hLowerF, hClF, hconsf, hcoverf, hmapf, hbytesf, hreserve, hNoF, hZeroF, hQf⟩
  refine ⟨after, cg, hspf, MallocngProcPreserved.trans hstate.2.1 hprocf,
    hvecf.trans hstate.2.2.1, h0f, hlrf, hregf, hwf, hiF, hsAfter, ?_, ?_, hLiveF.trans hLive,
    (by rw [hreservedf, hRes]; rfl), hcg, hcgsc, hslots, hfit, hclaim, hActiveF, ?_, ?_, ?_,
    hconsf, hcoverf, hmapf, hbytesf, hreserve, (by rw [← hInitial]; exact tierCAllocator_noOrphan_trans hTrace (by rw [hIvs]; exact hNoF)), hZeroF, ?_⟩
  · simpa only [totalLiveEffCost, hGroups] using hcostf
  · simpa only [totalLiveCount, hGroups] using hcountf
  · simpa only [hStable.active] using hLenF
  · intro k hk hk1 hk0
    simpa only [hStable.active] using hLowerF k hk hk1 (by simpa only [hStable.active] using hk0)
  · simpa only [totalClaimedSlots, hGroups] using hClF
  · apply Entails.trans hQf
    rw [tierCGroupDeepScratch_split]
    simp only [stackFrame, tierCGroupDeepScratch, hstate.1, hstate.2.1.2.2.1]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
