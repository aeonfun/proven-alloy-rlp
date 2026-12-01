module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotAllComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlotCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Exact real malloc argument setup, before executing the parent slot body. -/
def TierCAllocatorMallocSlotPrepared [RlpTierCHeapPlaced] (s : State) (sc req : Nat) (sf : State) : Prop :=
  sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
  MallocngProcPreserved s sf ∧ CalleeSavedPreserved s sf ∧
  sf.readReg64 .x0 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x1 = BitVec.ofNat 64 req ∧
  sf.readReg64 .lr = tierCSlotCallPl27.base + 768#64

/-- Real malloc argument instructions and BL followed by the entire original
alloc_slot body for every small size class, through the actual return+768.
The internal small-claim flow follows quiescent WF; no allocator premise,
independent success allowance or assumed recursive body is used. -/
theorem tierCAllocatorVm_malloc_slot_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s : State) (sc req : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hbrkStart : s.brkStart = brkStart)
    (hpc : s.pc = tierCSlotCallPl27.base + 756#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (tierCSlotCallPl27.base + 768#64) s
      (stackFrame s 528 ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (fun sf Q => ∃ sCall : State, TierCAllocatorMallocSlotPrepared s sc req sCall ∧
        tierCAllocatorSlotPostSized h n sInit sCall 0 sc req γ brkStart b st errno Frame 528 sf Q)
      (fun _ => ⌜False⌝) := by
  let P := stackFrame s 528 ∗
    MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame
  have hc := tierCAllocatorVm_malloc_slot_call s sc req hsc hpc hrun hx19 hx20
  refine SepWP.bind_sepPost hc (F := P) (by dsimp only [P]; sep_entail) ?_
  intro sCall hpcc hrunc hPrepared
  rcases hPrepared with ⟨hSp, hBrk, hMem, hPhys, hProc, hCS, h0, h1, hLr⟩
  have hWCall : MallocngWF tierCEnframeStoreAddrs.base brkStart sCall.brk b.liveCost b.peakCost st := hBrk.symm ▸ hw
  have hConserveCall : physPlusRw sCall = physPlusRw sInit := by
    unfold physPlusRw at hconserve ⊢; rw [hMem, hPhys]; exact hconserve
  have hClCall : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sCall.mem := by rw [hMem]; exact hcl
  have hSlot := tierCAllocatorVm_slot_all_complete h n sInit sCall 0 sc req γ brkStart b ivs st errno Frame
    hWCall hi (by decide) (tierCSmallClaims_initial hWCall) hsc hReq
    (by rw [State.readReg32, h0]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
    (by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt];
        have hb := slotStride_bounds_48 hsc; change req < 2 ^ 64; unfold nominalSlotCap at hReq; unfold slotStride at hb; omega)
    (hProc.2.2.2.1.trans hbrkStart) hpcc hrunc (by simpa only [State.spAligned, hSp] using hal)
    hClCall hf hcost hcount hsum hConserveCall (by rw [hMem]; exact hcover) (by rw [hMem]; exact hmapped)
  have hSlot' := SepWP.of_sameHooks
    (P := tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
    (Q := tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
    (by intro pc; simp only [tierCSlotCallPC27, tierCSlotEntryPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hClCall 26 (by decide)).of_base_code rfl rfl) hSlot
  rw [hLr] at hSlot'
  refine SepWP.weaken_pre (Entails.of_eq ?_) (SepWP.mono hSlot' ?_)
  · simp only [emp_sepConj]
    dsimp only [P]
    simp only [stackFrame, hSp, hBrk, hProc.2.2.1]
  · intro sf Q _ _ hp
    exact ⟨sCall, ⟨hSp, hBrk, hMem, hPhys, hProc, hCS, h0, h1, hLr⟩, hp⟩

end CaseStudies.AlloyRlp.Proofs
