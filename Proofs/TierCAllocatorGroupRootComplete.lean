module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootAllocateCore
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootFinish
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootAccounting
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7
import VerifiedLibraries.Mallocng.Proofs.LiveUserBandHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupSaved (sOrig : State) : SepProp :=
  AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28)

/-- Complete actual root-group branch: sequence/bounces/count/size selection,
real funded mmap, publication, initial slot claim, concrete absorption, every
saved-register restore and RET. Original reviewed resources fund the actual
mapping; no allocator or independent success premise is used. -/
theorem tierCAllocatorVm_group_root_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (F : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hCnt : cnt = Cost.cntSel sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64) (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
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
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
       tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F)
      (fun sf Q => ∃ unmap bounces seq cntf len mb actB,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        let after := tierCRootGroupSt st1 m mb sc (cntf - 1) (len / 4096) actB
        let cg := tierCRootGroup m mb sc (cntf - 1) (len / 4096) actB
        RootMmapParamsOk sc cntf len ∧ len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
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
          stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F))
      (fun _ => ⌜False⌝) := by
  have hReserved : st.reservedMetas ≠ [] := by rw [hRes]; simp
  have hRoot := tierCAllocatorVm_group_root_allocate_core h n sInit s inflight sc req cnt γ brkStart b ivs st errno
    (tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F)
    hw hi hReserved hsc hReq hlo hhi hgt hprod h25 hCnt hpc hrun hal
    hx0 hx4 hx6 hx20 hx21 hx22 hx24 hx25 hx27 hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupBouncePl26.base + 1112#64) hcl
  refine SepWP.seq hRoot ?_
  rintro sm Qm hpcm hrunm ⟨unmap, bounces, seq, cntf, len, mb, hOk, hRq, hLen, hPres, hi1,
    hspm, hprocm, hbrkm, h0m, h19m, h20m, h21m, h22m, h23m, h24m, h26m, hvrm,
    hMbNe, _, hMbDiv, hMbHi, hDisj, hdelta, hpermm, hphysm, hconservem, hUp, h8192, hreserve, hQm⟩
  apply SepWP.done hpcm hrunm
  intro _hclm
  let st1 := tierCGroupBookkeepingSt st unmap bounces seq
  let maplen := len / 4096
  have hmapEq : maplen * 4096 = len := Nat.div_mul_cancel hOk.2.2.2.1
  have hAlign : pageAlignUp len = len := by
    unfold pageAlignUp PAGE_SIZE; have := hOk.2.2.2.1; omega
  rw [hAlign] at hMbHi hDisj hdelta hpermm hphysm hQm
  have hMapPos : 0 < maplen := by have := hOk.2.2.1; dsimp only [maplen]; omega
  have hMbLo : 4096 ≤ mb.toNat := by
    have hn : 0 < mb.toNat := by
      have : mb.toNat ≠ 0 := by intro hz; apply hMbNe; apply BitVec.eq_of_toNat_eq; exact hz
      omega
    have hd := Nat.mod_eq_zero_of_dvd hMbDiv; omega
  have hAct1 : ∀ ha : sc < st1.ctx.active.length, st1.ctx.active[sc]'ha = 0#64 := hAct0
  have hRes1 : st1.reservedMetas = m :: st1.reservedMetas.tail := hRes
  -- The mapped-call post owns the complete current core, from which its WF is extracted.
  apply SepWP.weaken_pre hQm
  have hReorder : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost st1 ∗
      (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗ stackFrame s 64 ∗
      ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F) =
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost st1 ∗
        (tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗
          (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
          (stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F))) := by ac_rfl
  rw [hReorder]
  apply sepWP_coreSt_wf
  intro hw1
  have hFinish := tierCAllocatorVm_group_root_finish sOrig sm inflight sc cntf maplen γ brkStart m mb b.liveCost b.peakCost st1
    (stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)
    hw1 hsc (root_sc_pos hhi hgt) hAct1 hRes1 (hmapEq.symm ▸ hOk)
    hMbLo (Nat.mod_eq_zero_of_dvd hMbDiv) (hmapEq.symm ▸ hMbHi)
    (fun r hr => Arm64.DisjointRegions.symm (hmapEq.symm ▸ hDisj r hr)) hpcm hrunm (hspm.trans hsp)
    (by rw [State.spAligned, hspm]; simpa only [State.spAligned] using hal)
    h0m (h19m.trans hx19) h20m (h21m.trans hx21) (h22m.trans hx22) (h23m.trans hx23) (h24m.trans hx24)
    (hmapEq.symm ▸ h26m)
  apply SepWP.weaken_pre (P' := tierCGroupSaved sOrig ∗
    MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost st1 ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ (mb ↦ₛ List.replicate (maplen * 4096) 0#8) ∗
    memMapped mb (maplen * 4096) ∗ (stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F))
    (by rw [hmapEq]; sep_entail)
  dsimp only [tierCGroupSaved]
  refine SepWP.mono hFinish ?_
  rintro sf Qf _ _ ⟨actB, hActB, hspf, hpspf, hpermf, hphysf, h0f, hlrf, hrf, hwf, hEff, hCount, hZero, hQf⟩
  let after := tierCRootGroupSt st1 m mb sc (cntf - 1) maplen actB
  have hroots := tierCRootGroupSt_roots st1 m mb sc (cntf - 1) maplen actB hMapPos
  have hNoOld : MallocngNoOrphanMappings ivs (dynamicRootRegions st1) s.mem s.mem := by
    rw [hi1.2.2.1]; exact mallocngNoOrphanMappings_refl _ _
  have hNew : MmapNewInRegion mb (maplen * 4096) s.mem sm.mem := by
    intro a ha
    rw [hpermm, Memory.perm_mapZero] at ha
    split at ha
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact Or.inr (by simpa only [InRegion, hmapEq] using hcond.1)
    · exact Or.inl ha
  have hNo := tierCRootGroupSt_no_orphan st1 m mb sc (cntf - 1) maplen actB hMapPos hNoOld hNew hpermf
  have hconservef : physPlusRw sf = physPlusRw sInit := by
    unfold physPlusRw at hconservem ⊢
    rw [hphysf, rwBytes_congr (congrFun hpermf)]; exact hconservem
  have hupf : HeapRwUpgrade s.mem sf.mem ivs := by
    simpa only [HeapRwUpgrade, hpermf] using hUp
  have hbrkf : sf.brk = s.brk := hpspf.2.1.trans hbrkm
  have hstride := root_stride_ge_req (lastIdx := cntf - 1) (maplen := maplen) hsc hReq hMapPos
    (fun hl0 => hmapEq.symm ▸ hRq (by have := hOk.1; omega))
  refine ⟨unmap, bounces, seq, cntf, len, mb, actB, hOk, hLen, hspf, hbrkf,
    MallocngProcPreserved.trans hprocm hpspf.1, h0f, hlrf, hrf, hpspf.2.2.trans hvrm,
    hphysf.trans hphysm, hconservef, mappedDelta_perm_right hdelta hpermf, hupf, hNo,
    ?_, ?_, hwf, hEff.trans hPres.2.2.1, hCount.trans hPres.2.2.2.1, rfl, ?_,
    List.mem_cons_self, by simp [tierCRootGroup, newGroupSlots], hstride, rfl, hZero,
    hphysf.symm ▸ h8192, hphysf.symm ▸ hreserve, hQf⟩
  · rw [hroots.1, ← hi1.2.2.1]
  · rw [hroots.2.1, ← hi1.2.2.1, hmapEq]
  · intro U hUse hGroups
    exact tierCRootGroupSt_group_bound st1 m mb sc (cntf - 1) maplen U actB hGroups
      (by rw [hmapEq]; exact Nat.le_trans hLen (Cost.rootBytesAt_le_grpMax sc hUse))

end CaseStudies.AlloyRlp.Proofs
