module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapHeap
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopRead

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A recoverable MAYMOVE failure follows the original MAP_FAILED branch,
reassembles the actual old heap and user bytes, and executes complete funded
malloc/copy/free and all realloc restores through RET. -/
theorem realloc_mremap_failure [RlpTierCHeapPlaced]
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
    (h0 : s0.readReg64 .x0 = BitVec.allOnes 64)
    (hpc : s0.pc = tierCReallocPl31.base + 860#64) (hrun : s0.status = .Running)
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
        stackFrameAt (entry.sp - 80#64) 720 ∗ ((tp - 0xa4#64) ↦₃₂ 12#32) ∗
        (g.mem ↦ₛ mkSc63OldMapBs st.byteVal g oldData oldSz (origBs ++ tailBs)) ∗
        memMapped g.mem (g.maplen * 4096) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗ MallocngLiveAuth γ st.liveMap ∗
        (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MallocngTightBlock γ oldData oldSz 16)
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
  have hFull : (origBs ++ tailBs).length = oldSz := by simp only [List.length_append]; omega
  have hD := realloc_mremap_result_dispatch s0 (BitVec.allOnes 64) hpc hrun h0
  simp only [ite_true] at hD
  refine SepWP.bind_sepPost hD (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sm hpcm hrunm ⟨hspm, halm, hmemm, hphysm, hbrkm, hprocm, hcsm, _⟩
  have hPm := MallocngProcPreserved.trans hProc hprocm
  have hBm := hbrkm.trans hBrk
  have hMm : sm.mem.perm = entry.mem.perm := by rw [hmemm]; exact hPerm
  have hFm : sm.physMemAvail = entry.physMemAvail := hphysm.trans hPhys
  have hCSm : ReallocUntouchedCS entry sm :=
    ⟨hcsm.readReg64_x27.trans hCS.1, hcsm.readReg64_x28.trans hCS.2.1,
      hcsm.2.2.2.2.2.2.2.2.2.2.2.trans hCS.2.2⟩
  have hRestore := TierCReallocMremap.restore_failed_mremap_env
    (al := 16) γ tp brkStart bgt ivs entry sm hCount hwf hg hi
    origBs tailBs hFull hSlot hSc hBm (hPm.2.2.1.trans hTp)
    (hPm.2.2.2.1.trans hBrks) (entry.sp - 80#64) emp
  simp only [sepConj_emp] at hRestore
  have hRun := realloc_oop_initialized h n sInit entry sm γ tp brkStart oldData oldSz origBs tailBs
    hLen hTail bgt ivs request hold hreq hpcm hrunm (halm.trans hAl) (hspm.trans hSp) hAl0 hCSm
    (hcsm.readReg64_x19.trans h19) (hcsm.readReg64_x21.trans h21) (hcsm.readReg64_x23.trans h23)
    (by rw [hmemm]; exact hcl) hf hcost hcount
    (by unfold physPlusRw; rw [hFm, rwBytes_congr (congrFun hMm)]; exact hcon)
    (heapRwCover_of_perm _ _ _ ivs hcov (congrFun hMm)) (by simpa only [hMm] using hmap)
  refine SepWP.weaken_pre ?_ (SepWP.mono hRun ?_)
  · simp only [emp_sepConj]
    apply Entails.trans hRestore
    sep_entail
  · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, hQ⟩
    refine ⟨hspf, hcsf, MallocngProcPreserved.trans hPm hprocf,
      hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, ?_⟩
    simpa only [MallocngNoOrphanMappings, hMm] using hQ

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
