module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapBuffer
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapFailure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Complete actual individual-mmap realloc from its original validation
entry: equal-page skip, funded real MAYMOVE, successful ownership update,
and recoverable-failure malloc/copy/free all return the same exact initialized
heap resources. No allocator-success or branch premise is used. -/
theorem realloc_mremap_body [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hCount : MallocngCountIvsWF bgt ivs st)
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart entry.brk bgt.liveCost bgt.peakCost st)
    (g : GroupDesc) (hg : g ∈ st.groups) (hi : 0 < g.slots.length) (oldEff : Nat)
    (hSlot : g.slots[0]'hi = .liveUser oldData oldSz oldEff) (hSc : g.sc = 63)
    (hpc : s0.pc = tierCReallocPl31.base + 816#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (hLo : 131051 < request)
    (hRegs : ReallocReadRegs g 0 oldData oldSz (BitVec.ofNat 64 request) s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw entry = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem entry.mem ivs)
    (hmap : ∀ a, (entry.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗
        reallocReadPre tierCEnframeStoreAddrs st
          (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
            MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs))))
      (fun sf Q => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved entry sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots entry.mem sf.mem⌝ ∗
            stackFrame entry 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (request, origBs.take request))) := by
  have hNewHi : request ≤ MallocngMaxAllocSize := Nat.le_trans hreq hf.1
  have hNew64 : request < 2^64 := by unfold MallocngMaxAllocSize at hNewHi; omega
  have hFull : (origBs ++ tailBs).length = oldSz := by simp only [List.length_append]; omega
  obtain ⟨_, hLast0, _, hMpPos, _, _, _, _, hMemGe, hMemDvd, hMemFit, _, _, _,
      hLoP, _, hExtraBound, hOldSlotFit, _, _, hPageIdem, hNeedLo, hNeedDvd, _, _, _⟩ :=
    sc63_liveUser_bounds hCount hwf hg hi hSlot hSc hLo hNewHi
  let extra := oldData.toNat - (g.slotStart 0).toNat
  let needed := ((request + extra + 4115) / 4096) * 4096
  let oldMapBs := mkSc63OldMapBs st.byteVal g oldData oldSz (origBs ++ tailBs)
  have hOldMapLen : oldMapBs.length = g.maplen * 4096 :=
    mkSc63OldMapBs_length st.byteVal g oldData oldSz (origBs ++ tailBs) hFull
      (Nat.le_trans (by have ⟨_, _, hSt, _, _, _, _, _, _⟩ :=
        group_slot_bounds (hwf.groups_wf g hg) hi; omega) hLoP) (by omega)
  have hTwo : 2 * tierCFundingStepReserve h n ≤ s0.physMemAvail :=
    realloc_funding_current_reserves h n sInit s0 bgt ivs hCount hwf hf hcost hcount
      (by unfold physPlusRw; rw [hPhys, rwBytes_congr (congrFun hPerm)]; exact hcon)
      (heapRwCover_of_perm _ _ _ ivs hcov (congrFun hPerm))
  have hExt := TierCReallocMremap.extract_owned_mremap (al := 16)
    γ tp brkStart bgt ivs entry hwf hg hi origBs tailBs hFull hSlot hSc
    (entry.sp - 80#64) emp
  simp only [sepConj_emp] at hExt
  apply SepWP.weaken_pre (by simpa only [reallocReadPre] using hExt)
  apply SepWP.pure_elim; intro hOv
  have hOv0 : st.liveMap.ov oldData = 0 := by omega
  have hOff := realloc_zero_overhead_offset hwf hg hi hSlot hOv0
  have hNeedBound : needed ≤ tierCFundingStepReserve h n := realloc_mremap_needed_le_reserve h n request extra hreq hOff
  have hSum : request + extra + 4115 < 2^64 := by
    dsimp only [extra] at hExtraBound ⊢
    unfold MallocngMaxAllocSize at hNewHi
    unfold MaxAlignedAllocAlign at hExtraBound
    omega
  apply SepWP.exists_elim; intro errnoVal
  apply sepWP_pure_of_sat (φ := ∀ x, InRegion g.mem (g.maplen * 4096) x →
    entry.mem.perm x = some Perm.rw) (fun R hm => by
      intro x hx
      rw [sepConj_assoc] at hm
      have hrw := (IsBlock.pointsToBytes g.mem oldMapBs).perm_rw hm
        (by simpa only [hOldMapLen] using hx)
      simpa only [hPerm] using hrw)
  intro hOldRw
  let Rest := (g.metaPtr ↦ₛ g.metaBytes) ∗
    ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
    MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
    ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗ MallocngLiveAuth γ st.liveMap ∗
    (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗
    (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
    ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MallocngTightBlock γ oldData oldSz 16
  have hSetup := realloc_mremap_setup s0 g oldData oldSz request hSc (by omega)
    (by omega) hLoP hSum hpc hrun hRegs
  refine SepWP.bind_sepPost hSetup (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sm hpcm hrunm ⟨hspm, halm, hmemm, hphysm, hbrkm, hprocm, hcsm,
    h0m, h1m, h19m, h20m, h21m, h22m, h23m, h24m, h25m, h26m, hArgs⟩
  simp only [emp_sepConj]
  change sm.pc = tierCReallocPl31.base + (if g.maplen * 4096 = needed then 860#64 else 988#64) at hpcm
  have hPm := MallocngProcPreserved.trans hProc hprocm
  have hCSm : ReallocUntouchedCS entry sm :=
    ⟨hcsm.1.trans hCS.1, hcsm.2.1.trans hCS.2.1, hcsm.2.2.trans hCS.2.2⟩
  have hMM : sm.mem.perm = entry.mem.perm := by rw [hmemm]; exact hPerm
  have hCM : physPlusRw sm = physPlusRw sInit := by
    unfold physPlusRw; rw [hphysm, hmemm, hPhys, rwBytes_congr (congrFun hPerm)]; exact hcon
  by_cases he : g.maplen * 4096 = needed
  · have hBsEq : oldMapBs.take needed ++ List.replicate (needed - g.maplen * 4096) 0#8 = oldMapBs := by
      rw [← he, List.take_of_length_le (Nat.le_of_eq hOldMapLen), Nat.sub_self,
        List.replicate_zero, List.append_nil]
    have hRet := TierCReallocMremap.realloc_mremap_return h n γ tp brkStart bgt ivs entry sm st
      hCount hwf hg hi origBs tailBs hLen hTail hSlot hSc (newBase := g.mem) (needed := needed)
      (newSz := request) errnoVal hLo hNewHi rfl hMemGe (Nat.mod_eq_zero_of_dvd hMemDvd)
      (by rwa [← he]) hOldRw (Or.inl ⟨rfl, he.symm, hMM⟩)
      (by simpa only [he, ↓reduceIte] using hpcm) hrunm (hbrkm.trans hBrk) hPm hTp hBrks
      (hspm.trans hSp) (halm.trans hAl) hAl0 h0m h20m h21m h22m h24m h25m h26m hCSm
      sInit hCM hcov hmap (by rw [← he]; exact canMap_unmap_rw hOldRw)
      (by rw [hphysm]; omega)
    refine SepWP.weaken_pre ?_ hRet
    have hBsEq' : (mkSc63OldMapBs st.byteVal g oldData oldSz (origBs ++ tailBs)).take needed ++
        List.replicate (needed - g.maplen * 4096) 0#8 =
        mkSc63OldMapBs st.byteVal g oldData oldSz (origBs ++ tailBs) := hBsEq
    simp only [hBsEq', ← he]
    try dsimp only [oldMapBs, Rest]
    sep_entail
  · have hFund : needed ≤ sm.physMemAvail + g.maplen * 4096 := by rw [hphysm]; omega
    have hCall := realloc_mremap_buffer sm g.mem errnoVal oldMapBs (g.maplen * 4096) needed Rest
      hOldMapLen (by omega) (Nat.dvd_mul_left _ _) hMemDvd hMemFit (by omega) hNeedDvd hFund
      (by simpa only [he, ↓reduceIte] using hpcm) hrunm (halm.trans hAl) h0m
      (by rw [h1m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by rw [(hArgs he).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [needed] at *; omega)])
      (hArgs he).2 (by rw [hmemm]; exact hcl)
    refine SepWP.weaken_pre ?_ (SepWP.seq hCall ?_)
    · rw [hspm, hSp]
      have hTpM : sm.tpidrEl0 = tp := hPm.2.2.1.trans hTp
      rw [hTpM]
      dsimp only [Rest, oldMapBs]
      sep_entail
    · rintro sr Q hPCR hRunR ⟨hspR, hcsR, hclR, hprocR, hbrkR, hconR, hQ⟩
      apply SepWP.weaken_pre hQ
      have hPR := MallocngProcPreserved.trans hPm hprocR
      have hCSR : ReallocUntouchedCS entry sr :=
        ⟨hcsR.readReg64_x27.trans hCSm.1, hcsR.readReg64_x28.trans hCSm.2.1,
          hcsR.2.2.2.2.2.2.2.2.2.2.2.trans hCSm.2.2⟩
      have hTpM : sm.tpidrEl0 = tp := hPm.2.2.1.trans hTp
      simp only [ReallocMremapBufferResult, hTpM]
      by_cases hFail : sr.readReg64 .x0 = BitVec.allOnes 64
      · simp only [hFail, ↓reduceIte]
        wp_focus_pure; rintro ⟨hpR, hfR⟩
        have hFailRet := realloc_mremap_failure h n sInit entry sr γ tp brkStart oldData oldSz
          origBs tailBs hLen hTail bgt ivs st request hold hreq hCount hwf g hg hi oldEff hSlot hSc
          hFail hPCR hRunR (by simpa only [State.spAligned, hspR] using halm.trans hAl)
          (hspR.trans (hspm.trans hSp)) hAl0 hCSR (hfR.trans (hphysm.trans hPhys))
          (hpR.trans hMM) (hbrkR.trans (hbrkm.trans hBrk)) hPR hTp hBrks
          (hcsR.readReg64_x19.trans h19m) (hcsR.readReg64_x21.trans h21m)
          (hcsR.readReg64_x23.trans h23m) hclR hf hcost hcount hcon hcov hmap
        refine SepWP.weaken_pre ?_ hFailRet
        rw [hspm, hSp]
        dsimp only [Rest, oldMapBs]
        sep_entail
      · simp only [hFail, ↓reduceIte, sepExists_sepConj_left, sepExists_sepConj_right]
        apply SepWP.exists_elim; intro newBase
        wp_focus_pure
        rintro ⟨h0R, hn0, hn1, haR, hfitR, hpR, hfR, hcanR⟩
        have hGe : 4096 ≤ newBase.toNat := by
          obtain ⟨k, hk⟩ := haR
          have hk0 : k ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq (by simp [hk, hz]))
          omega
        have hCan : (entry.mem.unmapNonFrozen g.mem (g.maplen * 4096)).canMap newBase needed = true := by
          have hu : (sm.mem.unmapNonFrozen g.mem (g.maplen * 4096)).perm =
              (entry.mem.unmapNonFrozen g.mem (g.maplen * 4096)).perm := by
            funext a; simp only [Memory.perm_unmapNonFrozen, hMM]
          simpa only [Memory.canMap_congr hu] using hcanR
        have hRet := TierCReallocMremap.realloc_mremap_return h n γ tp brkStart bgt ivs entry sr st
          hCount hwf hg hi origBs tailBs hLen hTail hSlot hSc (newBase := newBase) (needed := needed)
          (newSz := request) errnoVal hLo hNewHi rfl hGe (Nat.mod_eq_zero_of_dvd haR) hfitR hOldRw
          (Or.inr ⟨sm.mem, hMM, hpR⟩) hPCR hRunR (hbrkR.trans (hbrkm.trans hBrk)) hPR hTp hBrks
          (hspR.trans (hspm.trans hSp)) (by simpa only [State.spAligned, hspR] using halm.trans hAl)
          hAl0 h0R (hcsR.readReg64_x20.trans h20m) (hcsR.readReg64_x21.trans h21m)
          (hcsR.readReg64_x22.trans h22m) (hcsR.readReg64_x24.trans h24m)
          (hcsR.readReg64_x25.trans h25m) (hcsR.readReg64_x26.trans h26m) hCSR
          sInit (hconR.trans hCM) hcov hmap hCan (by rw [hfR, hphysm]; omega)
        refine SepWP.weaken_pre ?_ hRet
        rw [hspm, hSp]
        dsimp only [Rest, oldMapBs]
        sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
