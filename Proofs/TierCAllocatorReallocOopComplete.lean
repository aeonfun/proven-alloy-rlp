module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original out-of-place realloc through funded stock malloc,
memcpy, complete stock free, both high-register restores and full RET.
The precise successor environment and global resources index the same roots. -/
theorem realloc_oop_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64) (oldBs : List (BitVec 8))
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hold : oldBs.length < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldBs.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        MallocngTightBlock γ oldData oldBs.length 16 ∗ (oldData ↦ₛ oldBs) ∗
        ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720)
      (fun sf Q => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
            MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
            memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
              (request - (oldBs.take request).length) ∗ stackFrame entry 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)) roots sf)) := by
  have hStack : stackFrameAt (entry.sp - 80#64) 720 =
      stackFrame s0 704 ∗ stackFrameAt (entry.sp - 80#64 - 704#64) 16 := by
    rw [show (720 : Nat) = 704 + 16 from rfl, stackFrameAt_split _ _ _ (by decide)]
    rw [stackFrame, hSp, stackFrameAt_eq_memRegion (entry.sp - 80#64) 704]
  have hRun := realloc_oop_malloc_copy_free h n sInit s0 γ tp brkStart oldData oldBs bgt ivs request
    hold hreq hpc hrun hAl h19 h21 h23 hcl hf hcost hcount hcon hcov hmap
  refine SepWP.weaken_pre ?_ (SepWP.seq (heapVecU8_frame hRun
    (F := ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64 - 704#64) 16)) ?_)
  · rw [hStack]; sep_entail
  · rintro su Qu hpcu hrunu ⟨Qb, hu, hQu⟩
    rcases hu with ⟨hspu, hprocu, hconu, hresu, roots, hcovu, hmapu, data, hw, hcsu, h20u, hQb⟩
    apply SepWP.weaken_pre (Entails.trans hQu (sepConj_mono_left hQb))
    wp_focus_pure; intro hNo
    have hCSu : ReallocUntouchedCS entry su := by
      rcases hcsu with ⟨_, _, _, _, _, _, _, _, h27, h28, _, hv⟩
      exact ⟨by simpa only [arm64_norm] using h27.trans hCS.1,
        by simpa only [arm64_norm] using h28.trans hCS.2.1,
        by simpa only [calleeSavedVRegs, arm64_norm] using hv.trans hCS.2.2⟩
    let Rest := MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
      memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
        (request - (oldBs.take request).length) ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)) roots su
    have hRet := realloc_oop_return entry su data Rest hpcu hrunu (hspu.trans hSp)
      (by simpa only [State.spAligned, hspu] using hAl) hAl0 h20u hCSu
    refine SepWP.weaken_pre ?_ (SepWP.mono hRet ?_)
    · apply Entails.trans (Q :=
        (stackFrame s0 704 ∗ stackFrameAt (entry.sp - 80#64 - 704#64) 16) ∗
          ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗ Rest)
        (by dsimp only [Rest]; sep_entail)
      rw [← hStack]
      sep_entail
    · rintro sf Q _ _ ⟨hphysf, hmemf, hbrkf, hprocf, hspf, hcsf, h0f, hQ⟩
      refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocu hprocf, ?_,
        (by rwa [hphysf]), roots, (by rwa [hmemf]), (by rwa [hmemf]), data, hw, h0f,
        Entails.trans hQ ?_⟩
      · unfold physPlusRw
        rw [hphysf, hmemf]
        exact hconu
      · apply Entails.pure_right (by simpa only [MallocngNoOrphanMappings, hmemf] using hNo)
        have he : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)) roots su =
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)) roots sf := by
          unfold MallocngEnv
          rw [hbrkf, hprocf.2.2.1, hprocf.2.2.2.1]
        dsimp only [Rest]
        rw [he]
        sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
