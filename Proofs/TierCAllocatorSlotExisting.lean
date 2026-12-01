module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotRestore

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual full-freed/freeable checks and optional rotations, active-mask
selection/bump, atomic activation and restores through the final pop entry. -/
theorem tierCAllocatorVm_slot_existing_ready [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 r19 r20 r27 r28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32)
    (hFrNe : g.freedMask ≠ 0#32)
    (s : State) (F : SepProp)
    (hpc : s.pc = tierCSlotFullPl26.base + 168#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h2 : s.readReg64 .x2 = g.metaPtr)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotFullPC26.rebase tierCSlotFullPl26.base (fun _ => none))
      (tierCSlotFullPl26.base + 520#64) s
      (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
        sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
        g1.sc = sc ∧ g1.availMask ≠ 0#32 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = g1.metaPtr) ∧
        sf.readReg64 .x2 = g1.metaPtr ∧ sf.readReg32 .x0 = g1.availMask ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x19 → r ≠ .x20 → r ≠ .x27 → r ≠ .x28 → sf.readReg64 r = s.readReg64 r) ∧
        Q = (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ F)) := by
  let saved := tierCSlotSaved4 sp0 r19 r20 r27 r28
  let tables := MallocngRoTablesA tierCEnframeStoreAddrs
  have hPre : (saved ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ tables ∗ F) =
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ tables ∗ saved ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  apply sepWP_coreSt_wf; intro hwf
  refine SepWP.seq (tierCAllocatorVm_slot_full_freed hsc s hwf hg hScEq hHead hAv0 hFrNe
    (tables ∗ saved ∗ F) hpc hrun h2 h22 h23) ?_
  rintro sm Qm hpcm hrunm ⟨st1, g1, hg1, _, hsp1, hal1, hpsp1, hperm1, hphys1,
    hpres1, hFlow1, hsc1, hav1, hfr1, hhead1, h2m, h4m, hr1, hQm⟩
  apply SepWP.weaken_pre hQm
  refine SepWP.seq (tierCAllocatorVm_slot_active_dispatch hsc hg1 hsc1 hhead1 hav1 hfr1
    sm (saved ∗ F) hpcm hrunm h2m h4m
    ((hr1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22)
    ((hr1 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23)) ?_
  rintro sn Qn hpcn hrunn ⟨st2, g2, hg2, _, hsp2, hal2, hpsp2, hperm2, hphys2,
    hpres2, hFlow2, hsc2, hav2, hmask2, hhead2, h2n, h22n, hr2, rfl⟩
  have hRn : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sn.brk liveCost peakCost st2 ∗ tables ∗ saved ∗ F) =
      (saved ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sn.brk liveCost peakCost st2 ∗ tables ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hRn)
  refine SepWP.mono (tierCAllocatorVm_slot_activate_restore hsc hg2 hsc2 hhead2 hav2 hmask2
    sn (tables ∗ F) hpcn hrunn (hsp2.trans (hsp1.trans hsp)) (hal2.trans (hal1.trans hal)) h2n h22n) ?_
  rintro sf Qf _ _ ⟨st3, g3, hg3, hspf, half, hpsp3, hperm3, hphys3, hpres3, hFlow3,
    hsc3, hav3, hhead3, h2f, h0f, h19f, h20f, h27f, h28f, hr3, hQf⟩
  refine ⟨st3, g3, hg3, hspf, half, hpsp1.trans (hpsp2.trans hpsp3),
    hperm3.trans (hperm2.trans hperm1), hphys3.trans (hphys2.trans hphys1),
    hpres1.trans (hpres2.trans hpres3), hFlow1.trans (hFlow2.trans hFlow3), hsc3, hav3, hhead3, h2f, h0f,
    h19f, h20f, h27f, h28f, ?_, hQf⟩
  intro r r0 r1 r2 r3 r4 r5 r6 r19 r20 r27 r28
  exact (hr3 r r0 r1 r3 r4 r5 r6 r19 r20 r27 r28).trans
    ((hr2 r r0 r1 r2 r3 r4 r5 r6).trans (hr1 r r0 r1 r2 r3 r4))

end CaseStudies.AlloyRlp.Proofs
