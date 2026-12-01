module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEntryCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original alloc_slot entry through the actual available-head branch and full
RET. Every ABI register, exact permission/physical state, complete concrete
successor and claimed slot are retained; only the real internal branch is split. -/
theorem tierCAllocatorVm_slot_fast_complete [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s0 : State) (F : SepProp)
    (u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hReq : req ≤ nominalSlotCap sc) (hAvNe : g.availMask ≠ 0#32)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let st1 := tierCSlotClaimedState st g
    let idx := ctz32DeBruijn g.availMask
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 idx ∧ AllocSlotStPres sc st st1 ∧ idx < 32 ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 ∧
        (∃ g1 ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g1.slots.length,
          g1.sc = sc ∧ req + 4 ≤ g1.stride ∧
          g1.metaPtr = st1.ctx.active[sc]'hAct ∧ g1.slots[idx]'hIdx = .claimed ∧ g1.isMmapped = false) ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧
        (Q ⊢ tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
          MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  dsimp only
  let saved := tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26)
  have hp := tierCAllocatorVm_slot_entry_core inflight sc req γ brkStart liveCost peakCost st g s0
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗ F)
    u29 u30 u21 u22 u23 u24 u25 u26 hwf hsc hHead h0 h1 hpc hrun hsp
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCSlotEntryPl26.base + 48#64) hcl
  have hPre : (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F) =
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗ F) := by ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  refine SepWP.seq hp ?_
  intro sm Qm hpcm hrunm ⟨hm, hem⟩
  rcases hm with ⟨hspm, hbrkm, hpermm, hphysm, hprocm, h0m, h1m, h2m, h3m,
    h19m, h20m, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hlrm, hvm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hwfm : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sm.brk liveCost peakCost st :=
    hbrkm.symm ▸ hwf
  have ha := tierCAllocatorVm_slot_available_core inflight γ brkStart liveCost peakCost st g sm
    (saved ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ F) hwfm hg hAvNe hpcm hrunm h2m
  have ha' := SepWP.of_sameHooks
    (P := tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
    (Q := tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
    (by intro pc; simp only [tierCSlotEntryPC26, tierCSlotDispatchPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 26 (by decide)).of_base_code rfl rfl) ha
  refine SepWP.weaken_pre ?_ (SepWP.seq ha' ?_)
  · refine Entails.trans hem (Entails.of_eq ?_)
    dsimp only [saved]; ac_rfl
  ·
    intro sn Qn hpcn hrunn ⟨⟨hspn, hmemn, hbrkn, hphysn, hprocn, hvn, h0n, hrn⟩, hen⟩
    have hwfn : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sn.brk liveCost peakCost st :=
      hbrkn.symm ▸ hwfm
    have hcln : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sn.mem := hmemn.symm ▸ hclm
    have hn2 : sn.readReg64 .x2 = g.metaPtr := (hrn .x2 (by decide)).trans h2m
    have hpop := tierCAllocatorVm_slot_pop_core inflight sc req γ brkStart liveCost peakCost st g sn
      s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
      (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
      (s0.readReg64 .x25) (s0.readReg64 .x26) F hwfn hg hsc hGsc hReq hAvNe hHead
      hpcn hrunn (hspn.trans hspm) (by simpa only [State.spAligned, hspn, hspm] using spAligned_sub96 hsp)
      h0n hn2
    have hpop' := SepWP.of_sameHooks
      (P := tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (Q := tierCSlotPopPC26.rebase tierCSlotPopPl26.base (fun _ => none))
      (by intro pc; simp only [tierCSlotEntryPC26, tierCSlotPopPC26, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hcln 26 (by decide)).of_base_code rfl rfl) hpop
    refine SepWP.weaken_pre ?_ (SepWP.mono hpop' ?_ (by wp_close_oom_default))
    · refine Entails.trans hen (Entails.of_eq ?_)
      rw [← hbrkn]; dsimp only [saved]; ac_rfl
    ·
      intro sf Qf hpcf hrunf ⟨hf, hpres, hidx, hwff, hclaimed, hef⟩
      rcases hf with ⟨hspf, hbrkf, hpermf, hphysf, hprocf, h0f, h19f, h20f,
        h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f, h29f, hlrf, hvf⟩
      refine ⟨hspf, ?_, MallocngProcPreserved.trans hprocm (MallocngProcPreserved.trans hprocn hprocf), hbrkf.trans (hbrkn.trans hbrkm),
        hpermf.trans ((congrArg Memory.perm hmemn).trans hpermm), hphysf.trans (hphysn.trans hphysm),
        h0f, hpres, hidx, hwff, hclaimed, hlrf, hef⟩
      exact ⟨h19f.trans ((hrn .x19 (by decide)).trans h19m),
        h20f.trans ((hrn .x20 (by decide)).trans h20m), h21f, h22f, h23f, h24f, h25f, h26f,
        h27f.trans ((hrn .x27 (by decide)).trans h27m), h28f.trans ((hrn .x28 (by decide)).trans h28m),
        h29f, hvf.trans (hvn.trans hvm)⟩
    
end CaseStudies.AlloyRlp.Proofs
