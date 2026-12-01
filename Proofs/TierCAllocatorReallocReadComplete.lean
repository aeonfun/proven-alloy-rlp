module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocSmallOop
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocLarge
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocSmallResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every real capacity/class/individual-mmap decision after the owned
metadata read, through complete in-place, funded out-of-place or MAYMOVE
execution and full RET. All cases return the same exact initialized-token,
current root/environment/cover and physical-reserve post. -/
theorem realloc_from_read [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 440#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (g : GroupDesc) (hg : g ∈ st.groups) (idx : Nat) (hi : idx < g.slots.length) (oldEff : Nat)
    (hSlot : g.slots[idx]'hi = .liveUser oldData oldSz oldEff)
    (hF : LiveUserBlockFacts st g idx oldData oldSz oldEff)
    (hRegs : ReallocReadRegs g idx oldData oldSz (BitVec.ofNat 64 request) s0)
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
  have hreq64 : request < 2^64 := by
    have hb := Nat.le_trans hreq hf.1
    rw [mallocngMaxAllocSize_eq] at hb
    omega
  by_cases hFit : request ≤ min ((g.slotEnd idx).toNat - oldData.toNat) 131051
  · have hNew : request ≤ 131051 := by omega
    have hCap : oldData.toNat + request ≤ (g.slotEnd idx).toNat := by
      have hh := hF.p_add_n_le_end
      omega
    by_cases hSc : g.sc ≤ sizeToClassUnits ((request + 3) / 16) + 1
    · apply sepWP_pure_of_sat (fun R hm =>
        satisfies_readRest_wf (Rest := ReallocSavedLo entry (entry.sp - 80#64) ∗
          ReallocSavedHi entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 720 ∗
          MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
          ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ MallocngTightBlock γ oldData oldSz 16 ∗
          (oldData ↦ₛ (origBs ++ tailBs)) ∗ R)
          (Satisfies.mono (by unfold reallocReadPre; sep_entail) hm))
      rintro ⟨hCount, hwf⟩
      have hReserve := realloc_funding_current_reserves h n sInit entry bgt ivs hCount hwf hf hcost hcount hcon hcov
      have hRun := realloc_small_fit_resources γ tp brkStart bgt ivs entry s0 st hg hi origBs tailBs
        hLen hTail hSlot hF hNew hCap hSc hpc hrun hPhys hPerm hBrk hProc hTp hBrks
        hSp hAl hAl0 hRegs hCS sInit h.staticIvs hcon hcov hmap
      refine SepWP.weaken_pre (by unfold reallocReadPre; exact Entails.refl _) (SepWP.seq hRun ?_)
      rintro sf Q hpcf hrunf ⟨roots, hPhysf, hPermf, hBrkf, hProcf, hSpf, hCSf, h0f,
        hConf, hCovf, hMapf, hQ⟩
      apply SepWP.weaken_pre hQ
      wp_focus_pure; intro hNo
      wp_focus_pure; intro hPure
      apply SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_right
        (tightInitBlock_wf γ 16 oldData request (origBs.take request))))
      wp_focus_pure; intro hWf
      apply SepWP.done hpcf hrunf
      refine ⟨hSpf, hCSf, hProcf, hConf, (by rw [hPhysf]; omega),
        roots, hCovf, hMapf, oldData, hWf, h0f, ?_⟩
      apply Entails.pure_right hNo
      apply Entails.trans (Q := ⌜(MallocngTightInitBlock γ 16).pureWf oldData
        (request, origBs.take request)⌝ ∗ _)
        (Entails.pure_right hPure (Entails.refl _))
      sep_entail
    · exact realloc_small_oop h n sInit entry s0 γ tp brkStart oldData oldSz origBs tailBs
        hLen hTail bgt ivs st request hold hreq g idx oldEff hF hNew hCap (by omega) hRegs
        hpc hrun hAl hSp hAl0 hCS hPhys hPerm hBrk hProc hTp hBrks
        hRegs.2.2.2.2.2.2.2.1 hRegs.2.2.2.2.2.2.2.2.2.1 hRegs.2.2.2.2.2.2.2.2.2.2.2.1
        hcl hf hcost hcount hcon hcov hmap
  · have hD := realloc_dispatch_args s0 g idx oldData oldSz request hreq64 hpc hrun hRegs
    dsimp only at hD
    rw [if_neg hFit] at hD
    refine SepWP.bind_sepPost hD (by simp only [emp_sepConj]; exact Entails.refl _) ?_
    rintro sm hpcm hrunm ⟨hP, hRm, h2m⟩
    simp only [emp_sepConj]
    rcases hP with ⟨hphys, hmem, hbrk, hproc, hsp, hal, h25, h26, h27, h28, hv⟩
    exact realloc_large_from_read h n sInit entry sm γ tp brkStart oldData oldSz origBs tailBs
      hLen hTail bgt ivs st request hold hreq hpcm hrunm (hal.trans hAl) (hsp.trans hSp) hAl0
      ⟨h27.trans hCS.1, h28.trans hCS.2.1, hv.trans hCS.2.2⟩
      (hphys.trans hPhys) ((congrArg Memory.perm hmem).trans hPerm) (hbrk.trans hBrk)
      (MallocngProcPreserved.trans hProc hproc) hTp hBrks
      g hg idx oldEff hi hSlot hF hRm h2m
      (by rw [hmem]; exact hcl) hf hcost hcount hcon hcov hmap

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
