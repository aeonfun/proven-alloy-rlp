module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotActive

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual activation, every exclusive retry, bounces update and saved-register
restoration, with the complete concrete successor ready for the final slot pop. -/
theorem tierCAllocatorVm_slot_activate_restore [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 r19 r20 r27 r28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32)
    (hActFrNe : ((2#32 <<< g.activeIdx) - 1#32) &&& g.freedMask ≠ 0#32)
    (s : State) (F : SepProp)
    (hpc : s.pc = tierCSlotActivatePl26.base + 264#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h2 : s.readReg64 .x2 = g.metaPtr)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotActivatePC26.rebase tierCSlotActivatePl26.base (fun _ => none))
      (tierCSlotActivatePl26.base + 520#64) s
      (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
        sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
        g1.sc = sc ∧ g1.availMask ≠ 0#32 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = g1.metaPtr) ∧
        sf.readReg64 .x2 = g1.metaPtr ∧ sf.readReg32 .x0 = g1.availMask ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x19 → r ≠ .x20 → r ≠ .x27 → r ≠ .x28 → sf.readReg64 r = s.readReg64 r) ∧
        Q = (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  let saved := tierCSlotSaved4 sp0 r19 r20 r27 r28
  have hPre : (saved ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ saved ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  refine SepWP.seq (tierCAllocatorVm_slot_activate hsc hg hScEq hHead hAv0 hActFrNe s (saved ∗ F) hpc hrun h2) ?_
  rintro sm Qm hpcm hrunm ⟨st1, g1, hg1, _, hsp1, hal1, hpsp1, hperm1, hphys1,
    hpres1, hFlow1, hmeta1, hsc1, hav1, hhead1, h2m, h0m, hr1, rfl⟩
  have hBm : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗ saved ∗ F) =
      (saved ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st1 ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hBm)
  refine SepWP.mono (tierCAllocatorVm_slot_bounces hsc hg1 hsc1 sm F hpcm hrunm
    (hsp1.trans hsp) (hal1.trans hal) h2m
    ((hr1 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22)) ?_
  rintro sf Qf _ _ ⟨st2, _, hspf, half, hpsp2, hperm2, hphys2, hpres2,
    hgroups2, hactive2, h0f, h2f, h19f, h20f, h27f, h28f, hr2, hQf⟩
  refine ⟨st2, g1, hgroups2.symm ▸ hg1, hspf, half, hpsp1.trans hpsp2,
    hperm2.trans hperm1, hphys2.trans hphys1, hpres1.trans hpres2,
    hFlow1.trans (TierCSlotClaimsPres.of_groups hgroups2),
    hsc1, hav1, ?_, h2f, ?_, h19f, h20f, h27f, h28f, ?_, hQf⟩
  · intro hAct
    simpa only [hactive2] using hhead1 (by simpa only [hactive2] using hAct)
  · change BitVec.setWidth 32 (sf.readReg64 .x0) = _
    rw [h0f, h0m]
    simp
  · intro r r0 r1 r3 r4 r5 r6 r19 r20 r27 r28
    exact (hr2 r r1 r3 r19 r20 r27 r28).trans (hr1 r r0 r1 r3 r4 r5 r6)

end CaseStudies.AlloyRlp.Proofs
