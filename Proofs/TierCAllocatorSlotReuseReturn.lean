module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotReuseDispatch

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete actual existing-group reuse from the drained-head dispatch,
including both dequeue aliases and every activation path through full RET. -/
theorem tierCAllocatorVm_slot_reuse_return [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (sp0 r19 r20 r27 r28 r29 ret r21 r22 r23 r24 r25 r26 : BitVec 64)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hScEq : g.sc = sc)
    (hReq : req ≤ nominalSlotCap sc) (hAv0 : g.availMask = 0#32) (hReuse : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr)
    (hHead : ∀ hAct : sc < st.ctx.active.length, st.ctx.active[sc]'hAct = g.metaPtr)
    (hpc : s.pc = tierCSlotSingletonPl26.base + 68#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (h3 : s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx)
    (h2 : s.readReg64 .x2 = g.metaPtr)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotSingletonPC26.rebase tierCSlotSingletonPl26.base (fun _ => none)) ret s
      (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
       tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ idx : Nat,
        sf.sp = sp0 ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 idx ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .lr = ret ∧
        AllocSlotStPres sc st st1 ∧ idx < 32 ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 ∧
        (∃ g1 ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g1.slots.length,
          g1.sc = sc ∧ req + 4 ≤ g1.stride ∧
          g1.metaPtr = st1.ctx.active[sc]'hAct ∧ g1.slots[idx]'hIdx = .claimed ∧ g1.isMmapped = false) ∧
        (TierCSmallClaims st → TierCSmallClaims st1) ∧
        totalClaimedSlots st1 = totalClaimedSlots st + 1 ∧
        (Q ⊢ tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
          tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗
          MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  let saved4 := tierCSlotSaved4 sp0 r19 r20 r27 r28
  let saved8 := tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26
  let tables := MallocngRoTablesA tierCEnframeStoreAddrs
  have hPre : (saved4 ∗ saved8 ∗ tables ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
        saved4 ∗ saved8 ∗ tables ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  apply sepWP_coreSt_wf; intro hwf
  refine SepWP.seq (tierCAllocatorVm_slot_reuse_dispatch inflight sc γ brkStart liveCost peakCost st g s
    (saved4 ∗ saved8 ∗ tables ∗ F) hwf hg hsc hScEq hAv0 hReuse hHead hpc hrun h1 h2 h3 h22 h23) ?_
  rintro sm Qm hpcm hrunm ⟨st1, g1, hg1, hsp1, hpsp1, hperm1, hphys1,
    hpres1, hFlow1, hsc1, hav1, hfr1, hhead1, h2m, hr1, hQm⟩
  have hReorder : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗
      saved4 ∗ saved8 ∗ tables ∗ F) =
      (saved4 ∗ saved8 ∗ tables ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQm (Entails.of_eq hReorder))
  refine SepWP.mono (tierCAllocatorVm_slot_existing_return inflight sc req γ brkStart liveCost peakCost st1 g1 sm F
      sp0 r19 r20 r27 r28 r29 ret r21 r22 r23 r24 r25 r26 hg1 hsc hsc1 hReq hav1 hfr1 hhead1
      hpcm hrunm (hsp1.trans hsp) (by simpa only [State.spAligned, hsp1] using hal) h2m
      ((hr1 .x22 (by decide) (by decide) (by decide) (by decide)).trans h22)
      ((hr1 .x23 (by decide) (by decide) (by decide) (by decide)).trans h23)) ?_ (by wp_close_oom_default)
  rintro sf Qf _ _ ⟨st2, idx, hspf, hpsp2, hperm2, hphys2, h0f,
      h19f, h20f, h27f, h28f, h21f, h22f, h23f, h24f, h25f, h26f, h29f, hlrf,
      hpres2, hidx, hwff, hclaimed, hSmall2, hCl2, hQf⟩
  exact ⟨st2, idx, hspf, hpsp1.trans hpsp2, hperm2.trans hperm1, hphys2.trans hphys1,
      h0f, h19f, h20f, h27f, h28f, h21f, h22f, h23f, h24f, h25f, h26f, h29f, hlrf,
      hpres1.trans hpres2, hidx, hwff, hclaimed,
      (fun hs => hSmall2 (hFlow1.small hs)), hCl2.trans (by rw [hFlow1.count]), hQf⟩

end CaseStudies.AlloyRlp.Proofs
