module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupBaseComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountTrace
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original caller words outside the four stores made by the group prefix. -/
abbrev tierCGroupSaved8 (sOrig : State) : SepProp :=
  tierCSlotSaved8 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
    (sOrig.readReg64 .x21) (sOrig.readReg64 .x22) (sOrig.readReg64 .x23)
    (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)

/-- Reassemble the actual four stored words with the original eight words. -/
theorem tierCGroupSaved_join (sOrig s0 : State)
    (hsp : s0.sp = sOrig.sp - 96#64)
    (h19 : s0.readReg64 .x19 = sOrig.readReg64 .x19)
    (h20 : s0.readReg64 .x20 = sOrig.readReg64 .x20)
    (h27 : s0.readReg64 .x27 = sOrig.readReg64 .x27)
    (h28 : s0.readReg64 .x28 = sOrig.readReg64 .x28) :
    (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
      (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig) = tierCGroupSaved sOrig := by
  simp only [tierCSlotExtraSaved, tierCGroupSaved8, tierCSlotSaved8, tierCGroupSaved,
    AllocSlotSaved12, hsp, h19, h20, h27, h28]
  have h16 : sOrig.sp - 96#64 + 16#64 = sOrig.sp - 80#64 := by bv_arith
  have h24 : sOrig.sp - 96#64 + 24#64 = sOrig.sp - 72#64 := by bv_arith
  have h80 : sOrig.sp - 96#64 + 80#64 = sOrig.sp - 16#64 := by bv_arith
  have h88 : sOrig.sp - 96#64 + 88#64 = sOrig.sp - 8#64 := by bv_arith
  rw [h16, h24, h80, h88]
  ac_rfl

/-- Uniform concrete result of the original new-group base case. All bounds
are the original reviewed bounds; this is internal execution vocabulary. -/
def tierCAllocatorGroupBasePost [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s0 : State) (inflight : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget) (st : MallocngSt)
    (errno : BitVec 32) (sc req : Nat) (Frame : SepProp) (sf : State) (Q : SepProp) : Prop :=
  ∃ after : MallocngSt, ∃ cg : GroupDesc,
    sf.sp = sOrig.sp ∧ MallocngProcPreserved s0 sf ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
    sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
    (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
      sf.readReg64 r = sOrig.readReg64 r) ∧
    MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
    MallocngCountIvsWF b (dynamicRootRegions after) after ∧ TierCSmallClaims after ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
    after.liveMap = st.liveMap ∧ after.reservedMetas = st.reservedMetas ∧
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
    MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions after) s0.mem sf.mem ∧
    (cg.isMmapped = true → ∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
    (Q ⊢ tierCGroupSaved sOrig ∗
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
      stackFrame s0 144 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- Join the actual returned metadata/count prefix to count dispatch and the
complete funded root branch. Prepared stack/ABI facts and small claims are
transported from the real prefix, rather than independently assumed at +820. -/
theorem tierCAllocatorVm_group_counted_base [RlpTierCHeapPlaced]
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
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig ∗ Frame)
      sc (st.ctx.usageByClass.getD sc 0#64) s Q)
    (hinflight : inflight ≤ 5) (hSmall : TierCSmallClaims st)
    (hge : 20 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hsp : s0.sp = sOrig.sp - 96#64) (h19 : s0.readReg64 .x19 = sOrig.readReg64 .x19)
    (h20 : s0.readReg64 .x20 = sOrig.readReg64 .x20)
    (h27 : s0.readReg64 .x27 = sOrig.readReg64 .x27)
    (h28 : s0.readReg64 .x28 = sOrig.readReg64 .x28)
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
      (tierCAllocatorGroupBasePost h n sInit sOrig s0 inflight γ brkStart b st errno sc req Frame)
      (fun _ => ⌜False⌝) := by
  have hTrace := tierCAllocatorGroupCountedPost_noOrphan hp hm hc
  have hstate := tierCAllocatorGroupCountedPost_state hp hm hc
  rcases hc with ⟨mid, cnt, hStable, hIvs, hMeta, hGroups, hLive, hRes, hw, hi, hSmallMid,
    hlo, hhi, hprod, h25cnt, hsm, hc1, hraw, hspc, halc, hpsp, hmem, hphys,
    hx19, hx2, hx4, hx20, hx21, hx23, hx22, hx24, hx27, hRegs, hQ⟩
  obtain ⟨hsMid, _⟩ := hSmallMid hSmall
  have hsum := tierCSmallClaims_profile_bytes h n hw hi (by omega) hsMid hcost hcount
  rw [← hi.2.2.1] at hsum
  have hUse : s.readReg64 .x2 = mid.ctx.usageByClass.getD sc 0#64 := by
    rw [hx2, hStable.usageByClass]
  have hActive : ∀ ha : sc < mid.ctx.active.length, mid.ctx.active[sc]'ha = 0#64 := by
    intro ha
    simpa only [hStable.active] using hAct0 (by simpa only [hStable.active] using ha)
  have hReserved : mid.reservedMetas = sm.readReg64 .x0 :: mid.reservedMetas.tail := by
    rw [hRes]; rfl
  have hstack : stackFrame s0 144 = stackFrame s 64 ∗ memRegion (s0.sp - 144#64) 80 := by
    simp only [stackFrame, hstate.1]
    rw [memRegion_split (s0.sp - 144#64) 80 64 (by decide)]
    rw [show s0.sp - 144#64 + 80#64 = s0.sp - 64#64 by bv_arith]
    exact sepConj_comm _ _
  let rest := memRegion (s0.sp - 144#64) 80 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ Frame
  have hPre : Q ⊢ MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost mid ∗
      stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
      tierCGroupSaved sOrig ∗ ((sm.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗ rest := by
    rw [hQ]
    have hEntrySp : prepared.sp = s0.sp := hp.1
    have hEntryT : prepared.tpidrEl0 = s0.tpidrEl0 := hp.2.1.2.2.1
    have hT : s.tpidrEl0 = s0.tpidrEl0 := hstate.2.1.2.2.1
    change (MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost mid ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      stackFrame prepared 144 ∗ ((sm.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
      ((prepared.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ _) ⊢ _
    rw [show stackFrame prepared 144 = stackFrame s0 144 by simp only [stackFrame, hEntrySp],
      hEntryT, hstack, hT]
    have hSave := tierCGroupSaved_join sOrig s0 hsp h19 h20 h27 h28
    have he : (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig ∗ Frame) =
        (tierCGroupSaved sOrig ∗ Frame) := by rw [← sepConj_assoc, hSave]
    rw [he]
    dsimp only [rest]
    sep_entail
  apply SepWP.weaken_pre hPre
  refine SepWP.mono (tierCAllocatorVm_group_base_complete h n sInit sOrig s (inflight + 1) sc req cnt γ brkStart
    (sm.readReg64 .x0) b ivsf mid errno rest hw hi (by omega) hUse hActive hReserved
    hge hsc hReq hlo hhi hprod h25cnt hsm hc1 (by rw [hx2]; exact hraw) hpc hrun (hstate.1.trans hsp) hal hx4 hx19
    hx20 hx21 hx22 hx23 hx24 (hstate.2.2.2.1.trans h25) hx27 hcl hf hcost hcount hsum
    hconserve hcover hmapped) ?_
  rintro sf Qf _ _ ⟨unmap, bounces, seq, cntf, len, mb, actB, hiF, hOk, hLen,
    hspf, hbrkf, hprocf, h0f, hlrf, hregf, hvecf, hphysf, hconsf, hdelta, hup, hno,
    hlen, hsumf, hwf, hcostf, hcountf, hreservedf, hbound, hcg, hslots, hfit, hclaim,
    hzero, h8192, hreserve, hQf⟩
  let book := tierCGroupBookkeepingSt mid unmap bounces seq
  let after := tierCRootGroupSt book (sm.readReg64 .x0) mb sc (cntf - 1) (len / 4096) actB
  let cg := tierCRootGroup (sm.readReg64 .x0) mb sc (cntf - 1) (len / 4096) actB
  have hsBook : TierCSmallClaims book := hsMid
  have hsAfter := tierCSmallClaims_root hsBook (sm.readReg64 .x0) mb sc (cntf - 1) (len / 4096) actB hsc
  obtain ⟨_, hcoverf⟩ := heap_physical_post sInit s sf ivsf (dynamicRootRegions after)
    hconserve hcover hup hno (by rw [hconsf]; exact hconserve.symm)
  have hmapf := heap_mappedCover_post h.staticIvs ivsf (dynamicRootRegions after) s sf hmapped hno
  refine ⟨after, cg, hspf, MallocngProcPreserved.trans hstate.2.1 hprocf,
    hvecf.trans hstate.2.2.1, h0f, hlrf, hregf, hwf, hiF, hsAfter, ?_, ?_, ?_, ?_,
    hcg, rfl, hslots, hfit, (fun _ => hclaim), ?_, ?_, ?_, ?_, hconsf, hcoverf, hmapf,
    tierCSmallClaims_profile_bytes h n hwf hiF (by omega) hsAfter hcost hcount, (by omega), (by rw [← hInitial]; exact tierCAllocator_noOrphan_trans hTrace hno), (fun _ => hzero), ?_⟩
  · simpa only [totalLiveEffCost, hGroups] using hcostf
  · simpa only [totalLiveCount, hGroups] using hcountf
  · change mid.liveMap = st.liveMap; exact hLive
  · rw [hreservedf, hRes]; rfl
  · intro ha
    simp only [after, tierCRootGroupSt, List.length_set] at ha
    simpa only [after, tierCRootGroupSt, cg, tierCRootGroup] using
      (List.getElem_set_self (l := book.ctx.active) (a := sm.readReg64 .x0)
        (by simpa only [List.length_set] using ha))
  · simp only [after, tierCRootGroupSt, List.length_set, book, tierCGroupBookkeepingSt, hStable.active]
  · intro k hk hk1 hk0
    have hk1' : k < (book.ctx.active.set sc (sm.readReg64 .x0)).length := hk1
    have he := List.getElem_set_ne (l := book.ctx.active) (a := sm.readReg64 .x0)
      (by omega : sc ≠ k) hk1'
    simpa only [after, tierCRootGroupSt, book, tierCGroupBookkeepingSt, hStable.active] using he
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hActLe, _⟩ := hwf.groups_wf _ hcg
    have hClaimed := (tierCRootGroupSt_claimed book (sm.readReg64 .x0) mb sc (cntf - 1)
      (len / 4096) actB hActLe).1
    change totalClaimedSlots after = totalClaimedSlots book + 1 at hClaimed
    rw [show totalClaimedSlots book = totalClaimedSlots st by
      simp only [totalClaimedSlots, book, tierCGroupBookkeepingSt, hGroups]] at hClaimed
    exact hClaimed
  · apply Entails.trans hQf
    have hT : s.tpidrEl0 = s0.tpidrEl0 := hstate.2.1.2.2.1
    rw [hstack, hT]
    dsimp only [rest]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
