module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotStack
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Original available-slot path through fullRET, with arbitrary incoming
scratch, exact claim accounting, small-claim flow and original resources
restored in the uniform recursive-caller post. -/
theorem tierCAllocatorVm_slot_fast_result [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (g : GroupDesc)
    (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6) (hSmall : TierCSmallClaims st)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hg : g ∈ st.groups) (hGsc : g.sc = sc) (hAv : g.availMask ≠ 0#32)
    (hHead : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = g.metaPtr)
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
      (stackFrame s0 240 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno Frame)
      (fun _ => ⌜False⌝) := by
  rw [tierCAllocator_slot_stack_open s0]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro ws
  apply SepWP.pure_elim
  intro hLen
  obtain ⟨u29, u30, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, hWords⟩ :=
    tierCAllocator_pointsToWords64_saved s0.sp ws hLen
  rw [hWords]
  let rest := tierCSlotSaved4 s0.sp u19 u20 u27 u28 ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame
  have hRun := tierCAllocatorVm_slot_fast_complete inflight sc req γ brkStart b.liveCost b.peakCost st g s0 rest
    u29 u30 u21 u22 u23 u24 u25 u26 hw hg hsc hGsc hReq hAv hHead h0 h1 hpc hrun hal hcl
  refine SepWP.weaken_pre (Entails.of_eq ?_) (SepWP.mono hRun ?_)
  · dsimp only [rest]; ac_rfl
  · rintro sf Q _ _ ⟨hsp, hCS, hProc, hbrk, hPerm, hPhys, h0f, hPres, hIdx, hwf, hClaim, hLr, hQ⟩
    let after := tierCSlotClaimedState st g
    let idx := ctz32DeBruijn g.availMask
    have hi1 := tierCAllocator_slot_counts hi hPres
    have hiF : MallocngCountIvsWF b (dynamicRootRegions after) after := hi1.2.2.1 ▸ hi1
    have hsF := tierCSmallClaims_pop hSmall g (hGsc ▸ hsc)
    obtain ⟨cg, hcg, hAct, hidx, hcgSc, hfit, hActive, hclaim, hNotMm⟩ := hClaim
    have hCoverF : HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) := by
      rw [← hi1.2.2.1]
      intro a ha
      exact hcover a (by rw [← hPerm]; exact ha)
    have hMappedF : ∀ a, (sf.mem.perm a).mapped = true →
        MallocngInIntervals (h.staticIvs ++ dynamicRootRegions after) a := by
      rw [← hi1.2.2.1]
      intro a ha
      exact hmapped a (by rw [← hPerm]; exact ha)
    have hConserveF : physPlusRw sf = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢
      rw [hPhys, rwBytes_congr (congrFun hPerm)]
      exact hconserve
    have hReserve := tierCAllocator_current_step_reserve h n sInit s0 b ivs hf hcost hsum hconserve hcover
    refine ⟨after, cg, idx, hsp, hCS, hProc, hLr, h0f, hwf, hiF, hsF,
      hPres.2.2.1, hPres.2.2.2.1, hPres.2.1, hPres.1,
      hPres.2.2.2.2.2.2.1, hPres.2.2.2.2.2.2.2.1,
      tierCSlotClaimedState_claimed hw hg hAv, hcg, hcgSc, hIdx, ⟨hidx, hclaim⟩, hfit,
      (fun _ => hActive.symm), hConserveF, hCoverF, hMappedF,
      tierCSmallClaims_profile_bytes h n hwf hiF (by omega) hsF hcost hcount, (by omega),
      mallocngNoOrphanMappings_of_perm_eq (hi1.2.2.1.symm.trans hi.2.2.1) hPerm, (fun hm => False.elim (by rw [hNotMm] at hm; cases hm)), ?_⟩
    apply Entails.trans hQ
    let saved := AllocSlotSaved12 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
      u19 u20 (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
      (s0.readReg64 .x25) (s0.readReg64 .x26) u27 u28
    have hSave : (tierCGroupSaved8 s0 ∗ tierCSlotSaved4 s0.sp u19 u20 u27 u28) = saved := by
      dsimp only [tierCGroupSaved8, tierCSlotSaved8, tierCSlotSaved4, saved, AllocSlotSaved12]
      ac_rfl
    have hReorder : (tierCGroupSaved8 s0 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗ rest) =
        (saved ∗ stackFrameAt (s0.sp - 96#64) 144 ∗
          MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
          ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame) := by
      rw [← hSave]; dsimp only [rest]; ac_rfl
    change (tierCGroupSaved8 s0 ∗ _) ⊢ _
    rw [hReorder]
    have hStack : stackFrame s0 240 = stackFrameAt s0.sp 96 ∗ stackFrameAt (s0.sp - 96#64) 144 := by
      rw [show stackFrame s0 240 = stackFrameAt s0.sp 240 by
        rw [stackFrameAt_eq_memRegion s0.sp 240 (by decide)]]
      exact stackFrameAt_split s0.sp 96 144
    rw [hStack]
    apply Entails.trans (sepConj_mono_left (saved12_entails_stackFrame96 _ _ _ _ _ _ _ _ _ _ _ _ _))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
