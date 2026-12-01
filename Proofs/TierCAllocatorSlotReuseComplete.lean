module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDrainedCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original alloc_slot entry through every existing-group reuse branch and
full RET. The real internal drained-head branch is split; concrete successor,
claimed slot, complete ABI and exact physical/permission state are proved. -/
theorem tierCAllocatorVm_slot_reuse_complete [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s0 : State) (F : SepProp)
    (u19 u20 u27 u28 u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hReq : req ≤ nominalSlotCap sc) (hAv0 : g.availMask = 0#32)
    (hReuse : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr)
    (hHead : ∀ hAct : sc < st.ctx.active.length, st.ctx.active[sc]'hAct = g.metaPtr)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ idx : Nat,
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 idx ∧ AllocSlotStPres sc st st1 ∧ idx < 32 ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 ∧
        (∃ g1 ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g1.slots.length,
          g1.sc = sc ∧ req + 4 ≤ g1.stride ∧
          g1.metaPtr = st1.ctx.active[sc]'hAct ∧ g1.slots[idx]'hIdx = .claimed ∧ g1.isMmapped = false) ∧
        (TierCSmallClaims st → TierCSmallClaims st1) ∧
        totalClaimedSlots st1 = totalClaimedSlots st + 1 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧
        (Q ⊢ tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
          tierCSlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗
          MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  let saved4u := tierCSlotSaved4 s0.sp u19 u20 u27 u28
  let saved8 := tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26)
  let tables := MallocngRoTablesA tierCEnframeStoreAddrs
  have hPre : (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗ saved4u ∗ tables ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F) =
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ saved4u ∗ tables ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  refine SepWP.seq (tierCAllocatorVm_slot_entry_core inflight sc req γ brkStart liveCost peakCost st g s0
    (saved4u ∗ tables ∗ F) u29 u30 u21 u22 u23 u24 u25 u26 hwf hsc hHead h0 h1 hpc hrun hal) ?_
  rintro sm Qm hpcm hrunm ⟨hm, hQm⟩
  rcases hm with ⟨hspm, hbrkm, hpermm, hphysm, hprocm, h0m, h1m, h2m, h3m,
    h19m, h20m, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hlrm, hvm⟩
  have hwfm : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sm.brk liveCost peakCost st :=
    hbrkm.symm ▸ hwf
  have hR1 : (saved8 ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st ∗ saved4u ∗ tables ∗ F) =
      (tierCSlotExtraSaved sm.sp u19 u20 u27 u28 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st ∗ saved8 ∗ tables ∗ F) := by
    rw [hspm, tierCSlotExtraSaved_sub96]; dsimp only [saved4u]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQm (Entails.of_eq hR1))
  refine SepWP.seq (tierCAllocatorVm_slot_drained_core inflight γ brkStart liveCost peakCost st g sm
    (saved8 ∗ tables ∗ F) u19 u20 u27 u28 hwfm hg hAv0 hpcm hrunm
    (by simpa only [State.spAligned, hspm] using spAligned_sub96 hal) h2m) ?_
  rintro sn Qn hpcn hrunn ⟨⟨hspn, hpermn, hbrkn, hphysn, hprocn, hvn, _h0n, hrn⟩, hQn⟩
  have h1n : sn.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64 := by
    rw [hrn .x1 (by decide), h1m]; simp [BitVec.ofNat_add]
  have hR2 : (tierCSlotExtraSaved sm.sp (sm.readReg64 .x19) (sm.readReg64 .x20)
      (sm.readReg64 .x27) (sm.readReg64 .x28) ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk liveCost peakCost st ∗ saved8 ∗ tables ∗ F) =
      (tierCSlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗
        saved8 ∗ tables ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sn.brk liveCost peakCost st ∗ F) := by
    rw [hspm, tierCSlotExtraSaved_sub96, hbrkn, h19m, h20m, h27m, h28m]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQn (Entails.of_eq hR2))
  refine SepWP.mono (tierCAllocatorVm_slot_reuse_return inflight sc req γ brkStart liveCost peakCost st g sn F
    s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28)
    (s0.readReg64 .x29) (s0.readReg64 .lr) (s0.readReg64 .x21) (s0.readReg64 .x22)
    (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26)
    hg hsc hGsc hReq hAv0 hReuse hHead hpcn hrunn (hspn.trans hspm)
    (by simpa only [State.spAligned, hspn, hspm] using spAligned_sub96 hal) h1n
    ((hrn .x3 (by decide)).trans h3m) ((hrn .x2 (by decide)).trans h2m)
    ((hrn .x22 (by decide)).trans h22m) ((hrn .x23 (by decide)).trans h23m)) ?_ (by wp_close_oom_default)
  rintro sf Qf _ _ ⟨st1, idx, hspf, hpspf, hpermf, hphysf, h0f,
    h19f, h20f, h27f, h28f, h21f, h22f, h23f, h24f, h25f, h26f, h29f, hlrf,
    hpres, hidx, hwff, hclaimed, hSmall, hCl, hQf⟩
  refine ⟨st1, idx, hspf,
    ⟨h19f, h20f, h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f, h29f,
      hpspf.2.2.trans (hvn.trans hvm)⟩,
    MallocngProcPreserved.trans hprocm (MallocngProcPreserved.trans hprocn hpspf.1),
    hpspf.2.1.trans (hbrkn.trans hbrkm), hpermf.trans (hpermn.trans hpermm), hphysf.trans (hphysn.trans hphysm),
    h0f, hpres, hidx, hwff, hclaimed, hSmall, hCl, hlrf, Entails.trans hQf (Entails.of_eq ?_)⟩
  ac_rfl

end CaseStudies.AlloyRlp.Proofs
