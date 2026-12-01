module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotExisting

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Existing freed slots: all actual full-freed/rotation/bump/atomic/bounces
paths followed by the real metadata bit pop, all ABI restores and full RET. -/
theorem tierCAllocatorVm_slot_existing_return [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (sp0 r19 r20 r27 r28 r29 ret r21 r22 r23 r24 r25 r26 : BitVec 64)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hScEq : g.sc = sc)
    (hReq : req ≤ nominalSlotCap sc) (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (hHead : ∀ hAct : sc < st.ctx.active.length, st.ctx.active[sc]'hAct = g.metaPtr)
    (hpc : s.pc = tierCSlotFullPl26.base + 168#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h2 : s.readReg64 .x2 = g.metaPtr)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotFullPC26.rebase tierCSlotFullPl26.base (fun _ => none)) ret s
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
      (saved4 ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
        tables ∗ saved8 ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  refine SepWP.seq (tierCAllocatorVm_slot_existing_ready hsc hg hScEq hHead hAv0 hFrNe s
    (saved8 ∗ F) hpc hrun hsp hal h2 h22 h23) ?_
  rintro sm Qm hpcm hrunm ⟨st1, g1, hg1, hsp1, hal1, hpsp1, hperm1, hphys1,
    hpres1, hFlow1, hsc1, hav1, hhead1, h2m, h0m, h19m, h20m, h27m, h28m, hr1, rfl⟩
  have hReorder : (saved4 ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗
      tables ∗ saved8 ∗ F) =
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗
        saved8 ∗ tables ∗ saved4 ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hReorder)
  apply sepWP_coreSt_wf; intro hwfm
  have hReorder' : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗
      saved8 ∗ tables ∗ saved4 ∗ F) =
      (saved8 ∗ tables ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗
        saved4 ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hReorder')
  refine SepWP.mono (tierCAllocatorVm_slot_pop_core inflight sc req γ brkStart liveCost peakCost st1 g1 sm
    sp0 r29 ret r21 r22 r23 r24 r25 r26 (saved4 ∗ F)
    hwfm hg1 hsc hsc1 hReq hav1 hhead1 hpcm hrunm hsp1 hal1 h0m h2m) ?_ (by wp_close_oom_default)
  rintro sf Qf _ _ ⟨hf, hpres2, hidx, hwff, hclaimed, hQf⟩
  rcases hf with ⟨hspf, hbrkf, hpermf, hphysf, hprocf, h0f, h19f, h20f,
    h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f, h29f, hlrf, hvf⟩
  refine ⟨tierCSlotClaimedState st1 g1, ctz32DeBruijn g1.availMask,
    hspf, hpsp1.trans ⟨hprocf, hbrkf, hvf⟩, hpermf.trans hperm1, hphysf.trans hphys1,
    h0f, h19f.trans h19m, h20f.trans h20m, h27f.trans h27m, h28f.trans h28m,
    h21f, h22f, h23f, h24f, h25f, h26f, h29f, hlrf,
    hpres1.trans hpres2, hidx, hwff, hclaimed,
    (fun hs => tierCSlotClaimedState_small (hFlow1.small hs) g1 (hsc1 ▸ hsc)),
    (tierCSlotClaimedState_claimed hwfm hg1 hav1).trans (by rw [hFlow1.count]), ?_⟩
  refine Entails.trans hQf (Entails.of_eq ?_)
  dsimp only [saved4, saved8, tables]; ac_rfl

end CaseStudies.AlloyRlp.Proofs
