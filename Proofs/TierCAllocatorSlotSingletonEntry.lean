module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDrainedCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual original slot entry through fully-drained singleton dequeue, both
link writes and null dispatch to group+640. All concrete heap/current accounting
and original saved-register words survive. -/
theorem tierCAllocatorVm_slot_singleton_entry [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s0 : State) (F : SepProp)
    (u19 u20 u27 u28 u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hAv0 : g.availMask = 0#32)
    (hFr0 : g.freedMask = 0#32) (hNext : g.next = g.metaPtr)
    (hHead : ∀ hAct : sc < st.ctx.active.length, st.ctx.active[sc]'hAct = g.metaPtr)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true) :
    let st1 := tierCSlotDequeuedSingleton st g sc
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (tierCSlotEntryPl26.base + 640#64) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F)
      (fun sf Q =>
        sf.sp = s0.sp - 96#64 ∧ sf.spAligned = true ∧
        PureStatePres s0 sf ∧ sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ totalClaimedSlots st1 = totalClaimedSlots st ∧
        MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = 0#64) ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x25 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        (Q ⊢ tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
          tierCSlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  dsimp only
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
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sn.brk liveCost peakCost st ∗
        tierCSlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗
        saved8 ∗ tables ∗ F) := by
    rw [hspm, tierCSlotExtraSaved_sub96, hbrkn, h19m, h20m, h27m, h28m]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQn (Entails.of_eq hR2))
  have hwfn : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sn.brk liveCost peakCost st :=
    hbrkn.symm ▸ hwfm
  have hwf1 := (tryAvail_dequeue_singleton_absorb hwfn hsc hg hGsc
    (hHead (by rw [hwfn.ctx_lens.1]; exact hsc)) hAv0 hFr0 hNext).1
  refine SepWP.mono (tierCAllocatorVm_slot_singleton inflight sc γ brkStart liveCost peakCost st g sn
    (tierCSlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗
      saved8 ∗ tables ∗ F)
    hwfn hg hsc hGsc hAv0 hFr0 hNext hHead hpcn hrunn h1n
    ((hrn .x2 (by decide)).trans h2m) ((hrn .x3 (by decide)).trans h3m)
    ((hrn .x22 (by decide)).trans h22m) ((hrn .x23 (by decide)).trans h23m)) ?_
  rintro sf Qf _ _ ⟨hspf, hbrkf, hpermf, hphysf, hprocf, hvf, hpres, hclaimed, hhead, hrf, hQf⟩
  have hkeep : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = sm.readReg64 r :=
    fun r r0 r1 r2 r4 => (hrf r r0 r1 r2 r4).trans (hrn r r0)
  refine ⟨hspf.trans (hspn.trans hspm),
    by simpa only [State.spAligned, hspf, hspn, hspm] using spAligned_sub96 hal,
    ⟨MallocngProcPreserved.trans hprocm (MallocngProcPreserved.trans hprocn hprocf),
      hbrkf.trans (hbrkn.trans hbrkm), hvf.trans (hvn.trans hvm)⟩,
    hpermf.trans (hpermn.trans hpermm), hphysf.trans (hphysn.trans hphysm),
    hpres, hclaimed, hbrkf.symm ▸ hwf1, hhead,
    (hkeep .x21 (by decide) (by decide) (by decide) (by decide)).trans h21m,
    (hkeep .x22 (by decide) (by decide) (by decide) (by decide)).trans h22m,
    (hkeep .x23 (by decide) (by decide) (by decide) (by decide)).trans h23m,
    (hkeep .x25 (by decide) (by decide) (by decide) (by decide)).trans h25m,
    (hkeep .x19 (by decide) (by decide) (by decide) (by decide)).trans h19m,
    (hkeep .x20 (by decide) (by decide) (by decide) (by decide)).trans h20m,
    (hkeep .x27 (by decide) (by decide) (by decide) (by decide)).trans h27m,
    (hkeep .x28 (by decide) (by decide) (by decide) (by decide)).trans h28m,
    Entails.trans hQf (Entails.of_eq ?_)⟩
  dsimp only [saved8, tables]; ac_rfl

end CaseStudies.AlloyRlp.Proofs
