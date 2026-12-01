module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotBaseComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedReady

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual prepared recursive entry retained for the successful parent-return
suffix. These facts are established by the real nested call instructions. -/
def TierCAllocatorParentPrepared [RlpTierCHeapPlaced] (s : State) (sc cnt : Nat) (sf : State) : Prop :=
  let pSc := sizeToClassUnits (cnt * sizeClass sc)
  let needed := cnt * slotStride sc + 12
  pSc < 48 ∧ sc < pSc ∧ needed ≤ nominalSlotCap pSc ∧
  allocSlotDepthBound pSc < allocSlotDepthBound sc ∧
  sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
  sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
  sf.readReg32 .x0 = BitVec.ofNat 32 pSc ∧ (sf.readReg64 .x1).toNat = needed ∧
  sf.readReg32 .x25 = BitVec.ofNat 32 pSc ∧
  sf.readReg64 .lr = tierCGroupNestedPl26.base + 1772#64 ∧
  (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
    r ≠ .x25 → r ≠ .lr → sf.readReg64 r = s.readReg64 r)

/-- Actual nested call setup and complete real recursive parent body for the
first nonbase class19. Parent geometry makes its class at least20, so its
whole original alloc_slot body is executed, covering every actual heap branch,
metadata source and funded root mapping through fullRET+1772. No parent-body,
allocator or allocation-success premise is assumed. This is an internal case
of the decreasing-depth induction, not a public input restriction. -/
theorem tierCAllocatorVm_group_parent_base [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s : State) (inflight sc cnt : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 5) (hSmall : TierCSmallClaims st)
    (h19 : sc = 19) (hv : ValidNestedCnt sc cnt)
    (hpc : s.pc = tierCGroupNestedPl26.base + 1636#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true) (hbrkStart : s.brkStart = brkStart)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let pSc := sizeToClassUnits (cnt * sizeClass sc)
    let needed := cnt * slotStride sc + 12
    SepWP (tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
      (tierCGroupNestedPl26.base + 1772#64) s
      (stackFrame s 240 ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (fun sf Q => ∃ sCall : State, TierCAllocatorParentPrepared s sc cnt sCall ∧
        tierCAllocatorSlotPost h n sInit sCall inflight pSc needed γ brkStart b st errno Frame sf Q)
      (fun _ => ⌜False⌝) := by
  dsimp only
  let other := (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
    (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)
  let rest := stackFrame s 240 ∗
    MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ other ∗ Frame
  have hRo : MallocngRoTablesA tierCEnframeStoreAddrs =
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
       (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ other) := by
    dsimp only [MallocngRoTablesA, MallocngRoTablesAt, other]; ac_rfl
  have hReady := tierCAllocatorVm_group_nested_ready s sc cnt rest (by omega) hv hpc hrun hx0 hx26
  have hPre : (stackFrame s 240 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame) =
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
       (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ rest) := by
    rw [hRo]; dsimp only [rest]; ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupNestedPl26.base) hcl
  refine SepWP.seq hReady ?_
  rintro sCall Qc hpcc hrunc ⟨hPsc, hGt, hFit, hDepth, hSp, hAl, hPure, hMem, hPhys, h0, h1, h25, hLr, hRegs, hQ⟩
  apply SepWP.done hpcc hrunc
  intro hClCall
  have hPrepared : TierCAllocatorParentPrepared s sc cnt sCall :=
    ⟨hPsc, hGt, hFit, hDepth, hSp, hAl, hPure, hMem, hPhys, h0, h1, h25, hLr, hRegs⟩
  have hWCall : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sCall.brk b.liveCost b.peakCost st :=
    hPure.2.1.symm ▸ hw
  have hConserveCall : physPlusRw sCall = physPlusRw sInit := by
    unfold physPlusRw at hconserve ⊢; rw [hMem, hPhys]; exact hconserve
  have hCoverCall : HeapRwCover sInit.mem sCall.mem ivs := by rw [hMem]; exact hcover
  have hMappedCall : ∀ a, (sCall.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
    rw [hMem]; exact hmapped
  have h0Call : (sCall.readReg32 .x0).toNat = sizeToClassUnits (cnt * sizeClass sc) := by
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hParent := tierCAllocatorVm_slot_base_complete h n sInit sCall inflight
    (sizeToClassUnits (cnt * sizeClass sc)) (cnt * slotStride sc + 12) γ brkStart b ivs st errno Frame
    hWCall hi hinflight hSmall (by omega) hPsc hFit h0Call h1
    (hPure.1.2.2.2.1.trans hbrkStart) hpcc hrunc (hAl.trans hal) hClCall hf hcost hcount hsum
    hConserveCall hCoverCall hMappedCall
  have hParent' := SepWP.of_sameHooks
    (P := tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
    (Q := tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
    (by intro pc; simp only [tierCGroupNestedPC26, tierCSlotEntryPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hClCall 26 (by decide)).of_base_code rfl rfl) hParent
  rw [hLr] at hParent'
  refine SepWP.weaken_pre (Entails.trans hQ ?_) (SepWP.mono hParent' ?_)
  · rw [hRo]
    dsimp only [rest]
    simp only [stackFrame, hSp, hPure.2.1, hPure.1.2.2.1]
    exact Entails.of_eq (by ac_rfl)
  · intro sf Q _ _ hp
    exact ⟨sCall, hPrepared, hp⟩

end CaseStudies.AlloyRlp.Proofs
