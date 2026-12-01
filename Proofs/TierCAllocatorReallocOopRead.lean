module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocRoutes

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Rejoin the exact concrete metadata-read resources with the complete
funded out-of-place body. All entry-to-return process and no-orphan facts
are transported over the proved actual prefix permission/physical equality. -/
theorem realloc_oop_from_read [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldSz)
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
  have hRepack := realloc_read_repack_env γ tp brkStart bgt ivs s0 st
    (MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs)))
    (hProc.2.2.1.trans hTp) (hProc.2.2.2.1.trans hBrks)
  rw [hBrk] at hRepack
  have hRun := realloc_oop_initialized h n sInit entry s0 γ tp brkStart oldData oldSz origBs tailBs
    hLen hTail bgt ivs request hold hreq hpc hrun hAl hSp hAl0 hCS h19 h21 h23 hcl hf hcost hcount
    (by unfold physPlusRw; rw [hPhys, rwBytes_congr (congrFun hPerm)]; exact hcon)
    (heapRwCover_of_perm _ _ _ ivs hcov (congrFun hPerm)) (by simpa only [hPerm] using hmap)
  refine SepWP.weaken_pre ?_ (SepWP.mono hRun ?_)
  · apply Entails.trans (Q :=
      reallocReadPre tierCEnframeStoreAddrs st
        (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
          MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs))) ∗
      ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64) 720) (by sep_entail)
    apply Entails.trans (sepConj_mono_left hRepack)
    sep_entail
  · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, hQ⟩
    refine ⟨hspf, hcsf, MallocngProcPreserved.trans hProc hprocf,
      hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, ?_⟩
    simpa only [MallocngNoOrphanMappings, hPerm] using hQ

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
