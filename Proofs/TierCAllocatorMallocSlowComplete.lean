module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlotComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlotFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual slow malloc call through all original slot recursion and the
original return/enframe/ABI/RET suffix. The concrete count invariant supplies
all metadata/group bounds, and quiescent WF supplies no pending metadata.
No allocator, recursive-body or allocation-success premise is used. -/
theorem tierCAllocatorVm_malloc_slow_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (sc req : Nat)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp : saved.tpidrEl0 = tp) (hbrkStart : saved.brkStart = brkStart)
    (hpc : s.pc = tierCSlotCallPl27.base + 756#64) (hrun : s.status = .Running)
    (hsp : s.sp = saved.sp - 80#64) (hal : saved.spAligned = true)
    (hProc : MallocngProcPreserved saved s) (hCS : MallocImplUntouchedCS saved s)
    (hPerm : s.mem.perm = saved.mem.perm)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (saved.readReg64 .lr) s
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req saved sf roots))
      (fun _ => ⌜False⌝) := by
  have htpS : s.tpidrEl0 = tp := hProc.2.2.1.trans htp
  have hbrkS : s.brkStart = brkStart := hProc.2.2.2.1.trans hbrkStart
  have hAlign : saved.sp &&& 15#64 = 0#64 := by simpa only [State.spAligned, beq_iff_eq] using hal
  have hAlS : s.spAligned = true := by
    simpa only [State.spAligned, hsp] using sp_sub_80_aligned hAlign
  have hStack : stackFrameAt (saved.sp - 80#64) 624 =
      stackFrame s 528 ∗ memRegion (s.sp - 624#64) 96 := by
    rw [← hsp]
    rw [stackFrameAt_eq_memRegion s.sp 624 (by decide)]
    simp only [stackFrame]
    rw [memRegion_split (s.sp - 624#64) 96 528 (by decide)]
    rw [show s.sp - 624#64 + 96#64 = s.sp - 528#64 by bv_omega]
    exact sepConj_comm _ _
  simp only [MallocngRuntime, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errno
  let Frame := MallocImplSavedRegs saved (saved.sp - 80#64) ∗ memRegion (s.sp - 624#64) 96 ∗
    ((tierCEnframeStoreAddrs.libc + 3#64) ↦₈ 0#8)
  have hSlot := tierCAllocatorVm_malloc_slot_complete h n sInit s sc req γ brkStart b ivs st errno Frame
    hw hi hsc hReq hbrkS hpc hrun hAlS hx19 hx20 hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCSlotCallPl27.base + 768#64) hcl
  refine SepWP.weaken_pre ?_ (SepWP.seq hSlot ?_)
  · rw [hStack, htpS]
    dsimp only [Frame]
    sep_entail
  · rintro sr Qr hpcr hrunr ⟨sCall, hPrepared, after, cg, idx, hSpR, hCSR, hProcR, hLrR, h0R,
      hwR, hiR, hSmallR, hCostR, hCountR, hLiveR, hResR, hLenR, hLowerR, hClaimR,
      hCg, hSc, hIdx32, ⟨hIdx, hClaim⟩, hFit, hAct, hCon, hCov, hMap, hBytes, hReserve, hNo, hZero, hQr⟩
    rcases hPrepared with ⟨hSpCall, hBrkCall, hMemCall, hPhysCall, hProcCall, hCSCall, h0Call, h1Call, hLrCall⟩
    apply SepWP.done hpcr hrunr
    intro hclr
    have hCSAll := hCSCall.trans hCSR
    have hProcAll := MallocngProcPreserved.trans hProc (MallocngProcPreserved.trans hProcCall hProcR)
    have hNoRes : after.reservedMetas = [] := by
      rw [hResR]
      have hInf := hw.inflight_wf
      cases he : st.reservedMetas with
      | nil => rfl
      | cons _ _ => rw [he] at hInf; simp at hInf
    have hPeak : b.peakCount ≤ (mallocngAllocBudget true req b).peakCount := by
      dsimp [mallocngAllocBudget]; omega
    have hMeta : after.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req b).peakCount) / 101 := by
      have hMetaR := hiR.2.2.2.2.1
      have hDiv := Nat.div_le_div_right (c := 101) (by omega : 88 + 8 * b.peakCount ≤ 88 + 8 * (mallocngAllocBudget true req b).peakCount)
      omega
    have hGrp := hiR.2.2.2.2.2.mono (V := (mallocngAllocBudget true req b).peakCount + 6) (by omega)
    have hNoSaved : MallocngNoOrphanMappings ivs (dynamicRootRegions after) saved.mem sr.mem := by
      rw [hi.2.2.1]
      exact mallocngNoOrphanMappings_congr_perm rfl rfl (by rw [hMemCall]; exact hPerm) rfl hNo
    have hUntouched : MallocImplUntouchedCS saved sr :=
      ⟨hCSAll.readReg64_x26.trans hCS.1, hCSAll.readReg64_x27.trans hCS.2.1,
        hCSAll.readReg64_x28.trans hCS.2.2.1, hCSAll.vregs.trans hCS.2.2.2⟩
    have hFinish := tierCAllocatorVm_malloc_slot_finish_roots (γ := γ) hclr hi hCountR hMeta hGrp hNoSaved hwR hNoRes
      hsc (by omega) hAct hCg hIdx hClaim hReqMax hFit
      (by simpa only [hSc] using hSc2) (by simpa only [hSc] using hSc24)
      (by simpa only [hSc] using hSc24M)
      (fun hh => by rw [hSc] at hh; omega) (fun hh => by rw [hSc] at hh; omega)
      hZero htp hbrkStart hpcr hrunr (hSpR.trans (hSpCall.trans hsp)) hAlign hProcAll hUntouched
      (by rw [State.readReg32, h0R]; bv_omega)
      (hCSAll.readReg64_x19.trans hx19) (hCSAll.readReg64_x20.trans hx20)
      (hCSAll.readReg64_x24.trans hx24) (hCSAll.readReg64_x25.trans hx25)
    have hFinish' := SepWP.of_sameHooks
      (P := tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (Q := tierCSlotReturnPC27.rebase tierCSlotReturnPl27.base (fun _ => none))
      (by intro pc; simp only [tierCSlotCallPC27, tierCSlotReturnPC27, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclr 27 (by decide)).of_base_code rfl rfl) hFinish
    refine SepWP.weaken_pre (Entails.trans hQr ?_) (SepWP.mono hFinish' ?_ (by wp_close_oom_default))
    · rw [hStack]
      simp only [MallocngRuntime, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_right errno ?_
      dsimp only [Frame]
      simp only [stackFrame, hSpCall, hProcCall.2.2.1, htpS]
      sep_entail
    · rintro sf Qf _ _ ⟨hSpF, hBrkF, hPermF, hPhysF, hProcF, hCSF, hQf⟩
      refine ⟨dynamicRootRegions after, hSpF, hCSF, hProcF, ?_, by omega, ?_, ?_, hQf⟩
      · unfold physPlusRw at hCon ⊢
        rw [hPhysF, rwBytes_congr (congrFun hPermF)]
        exact hCon
      · intro a ha
        exact hCov a (by rw [← hPermF]; exact ha)
      · intro a ha
        exact hMap a (by rw [← hPermF]; exact ha)


/-- Original slow-call interface, retaining the complete machine result. -/
theorem tierCAllocatorVm_malloc_slow_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (sc req : Nat)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp : saved.tpidrEl0 = tp) (hbrkStart : saved.brkStart = brkStart)
    (hpc : s.pc = tierCSlotCallPl27.base + 756#64) (hrun : s.status = .Running)
    (hsp : s.sp = saved.sp - 80#64) (hal : saved.spAligned = true)
    (hProc : MallocngProcPreserved saved s) (hCS : MallocImplUntouchedCS saved s)
    (hPerm : s.mem.perm = saved.mem.perm)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (saved.readReg64 .lr) s
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req saved sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_slow_resources h n sInit saved s γ tp brkStart b ivs st sc req hw hi hsc hReq hReqMax hSc2 hSc24 hSc24M htp hbrkStart hpc hrun hsp hal hProc hCS hPerm hx19 hx20 hx24 hx25 hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
