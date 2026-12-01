module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPrepareMid
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEmptyEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDrainedCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original classes14..19 slot entry and actual new-group branch through all
metadata/count/root/nested recursion and full return. Additional scratch is
framed across the original prefix and returned without initial-value assumptions. -/
theorem tierCAllocatorVm_slot_empty_mid [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp)
    (u19 u20 u27 u28 u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 3) (hSmall : TierCSmallClaims st)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memRegion (s0.sp - 432#64) 192 ∗ Frame)
      (fun sf Q => ∃ groupEntry : State,
        groupEntry.sp = s0.sp - 96#64 ∧ PureStatePres s0 groupEntry ∧ groupEntry.mem.perm = s0.mem.perm ∧
        tierCAllocatorGroupBasePost h n sInit s0 groupEntry inflight γ brkStart b st errno sc req (memRegion (s0.sp - 432#64) 192 ∗ Frame) sf Q)
      (fun _ => ⌜False⌝) := by
  let rest := tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
    ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memRegion (s0.sp - 432#64) 192 ∗ Frame
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCSlotEntryPl26.base + 632#64) hcl
  refine SepWP.seq (tierCAllocatorVm_slot_empty_entry inflight sc req γ brkStart b.liveCost b.peakCost st s0 rest
    u29 u30 u21 u22 u23 u24 u25 u26
    hw hsc hAct0 h0 h1 hpc hrun hal) ?_
  rintro sg Qg hpcg hrung ⟨⟨hspg, hbrkg, hpermg, hphysg, hprocg,
    _h0g, _h1g, _h2g, _h3g, h19g, h20g, h21g, h22g, h23g, _h24g,
    h25g, _h26g, h27g, h28g, _hlrg, hvg⟩, hQg⟩
  apply SepWP.done hpcg hrung
  intro hclg
  have hwg : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sg.brk b.liveCost b.peakCost st :=
    hbrkg.symm ▸ hw
  have hconsg : physPlusRw sg = physPlusRw sInit := by
    unfold physPlusRw at hconserve ⊢
    rw [hphysg, rwBytes_congr (congrFun hpermg)]
    exact hconserve
  have hcovg : HeapRwCover sInit.mem sg.mem ivs := by
    intro a ha
    exact hcover a (by rw [← hpermg]; exact ha)
  have hmapg : ∀ a, (sg.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
    intro a ha
    exact hmapped a (by rw [← hpermg]; exact ha)
  have hBase := tierCAllocatorVm_group_prepare_mid h n sInit s0 sg inflight γ brkStart b ivs st errno sc req Frame u19 u20 u27 u28
    h21g h22g h23g h25g hge14 hsc hReq hAct0 hwg hi hinflight hSmall
    (hprocg.2.2.2.1.trans hbrkStart) hpcg hrung
    (by simpa only [State.spAligned, hspg] using spAligned_sub96 hal)
    hspg h19g h20g h27g h28g hclg hf hcost hcount hsum hconsg hcovg hmapg
  have hDeep : sg.sp - 336#64 = s0.sp - 432#64 := by rw [hspg]; bv_omega
  simp only [tierCGroupMidScratch, hDeep] at hBase
  have hBase' := SepWP.of_sameHooks
    (P := tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
    (Q := tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
    (by intro pc; simp only [tierCSlotEntryPC26, tierCGroupPrepPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclg 26 (by decide)).of_base_code rfl rfl) hBase
  refine SepWP.weaken_pre (Entails.trans hQg ?_) (SepWP.mono hBase' ?_)
  · dsimp only [rest]
    rw [hspg, tierCSlotExtraSaved_sub96]
    have hStack : stackFrame sg 144 = stackFrameAt (s0.sp - 96#64) 144 := by
      rw [stackFrameAt_eq_memRegion (s0.sp - 96#64) 144 (by decide)]
      simp only [stackFrame, hspg]
    rw [hStack, hprocg.2.2.1]
    change _ ⊢ _
    rw [show nestedMpl.ρ "__libc" = tierCEnframeStoreAddrs.libc from rfl]
    exact Entails.of_eq (by dsimp only [tierCGroupSaved8]; ac_rfl)
  · intro sf Q _ _ hp
    exact ⟨sg, hspg, ⟨hprocg, hbrkg, hvg⟩, hpermg, hp⟩

end CaseStudies.AlloyRlp.Proofs
