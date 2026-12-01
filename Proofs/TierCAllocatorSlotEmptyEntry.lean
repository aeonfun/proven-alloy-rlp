module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotActiveEntry
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original alloc_slot entry, actual prologue and null active-head dispatch
through the new-group prologue, with complete concrete heap ownership and
exact saved words/permissions/physical capacity retained. -/
theorem tierCAllocatorVm_slot_empty_entry [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (s0 : State) (F : SepProp)
    (u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk liveCost peakCost st)
    (hsc : sc < 48)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = 0#64)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (tierCSlotEntryPl26.base + 632#64) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F)
      (fun sf Q => (sf.sp = s0.sp - 96#64 ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (sc + 10) ∧
        sf.readReg64 .x2 = 0#64 ∧ sf.readReg64 .x3 = tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = BitVec.ofNat 64 req ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0) ∧
        (Q ⊢ tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st ∗ F)) := by
  refine SepWP.seq (tierCAllocatorVm_slot_entry_active_core inflight sc req γ brkStart liveCost peakCost
    st 0#64 s0 F u29 u30 u21 u22 u23 u24 u25 u26 hwf hsc hHead h0 h1 hpc hrun hsp) ?_
  rintro sm Qm hpcm hrunm ⟨hm, hQm⟩
  rcases hm with ⟨hspm, hbrkm, hpermm, hphysm, hprocm, h0m, h1m, h2m, h3m,
    h19m, h20m, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hlrm, hvm⟩
  apply SepWP.weaken_pre hQm
  refine SepWP.mono (tierCAllocatorVm_slot_empty sm _ hpcm hrunm h2m) ?_
  rintro sf Qf _ _ ⟨⟨hspf, hmemf, hbrkf, hphysf, hprocf, hvf, hrf⟩, hQf⟩
  refine ⟨⟨hspf.trans hspm, hbrkf.trans hbrkm, (congrArg Memory.perm hmemf).trans hpermm,
    hphysf.trans hphysm, MallocngProcPreserved.trans hprocm hprocf,
    (hrf .x0).trans h0m, (hrf .x1).trans h1m, (hrf .x2).trans h2m,
    (hrf .x3).trans h3m, (hrf .x19).trans h19m, (hrf .x20).trans h20m,
    (hrf .x21).trans h21m, (hrf .x22).trans h22m, (hrf .x23).trans h23m,
    (hrf .x24).trans h24m, (hrf .x25).trans h25m, (hrf .x26).trans h26m,
    (hrf .x27).trans h27m, (hrf .x28).trans h28m, (hrf .lr).trans hlrm, hvf.trans hvm⟩, ?_⟩
  simpa only [hbrkf] using hQf

end CaseStudies.AlloyRlp.Proofs
