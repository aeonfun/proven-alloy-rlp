module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The live-cost bound needed to normalize an out-of-place realloc budget
is a consequence of actual heap authority and the owned tight block. -/
theorem liveCost_ge_of_env_tight [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) (p : BitVec 64) (sz : Nat) (R : SepProp)
    (hm : s.mem ⊨ MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s ∗
      MallocngTightBlock γ p sz 16 ∗ R) : max sz VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤ bgt.liveCost := by
  exact liveCost_ge_of_env_block γ tierCEnframeStoreAddrs tp brkStart bgt ivs s p sz R
    (Satisfies.mono (sepConj_mono_right (sepConj_mono_left
      (mallocngTightBlock_to_token γ p sz 16))) hm)

/-- Complete funded out-of-place realloc with the exact initialized-prefix
and normalized next-budget post used by real vector growth. The budget
normalization derives the old live cost from ownership, and arbitrary copied
suffix bytes are forgotten to precisely the reviewed initialized prefix. -/
theorem realloc_oop_initialized [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldSz)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs)) ∗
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
            stackFrame entry 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (request, origBs.take request))) := by
  have hFull : (origBs ++ tailBs).length = oldSz := by simp only [List.length_append]; omega
  have hreq64 : request < 2^64 := by
    have hb := Nat.le_trans hreq hf.1
    rw [mallocngMaxAllocSize_eq] at hb
    omega
  apply sepWP_pure_of_sat (φ := max oldSz VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤ bgt.liveCost)
    (fun R hm => liveCost_ge_of_env_tight γ tp brkStart bgt ivs s0 oldData oldSz
      ((oldData ↦ₛ (origBs ++ tailBs)) ∗ ReallocSavedLo entry (entry.sp - 80#64) ∗
        ReallocSavedHi entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 720 ∗ R)
      (by simpa only [sepConj_assoc] using hm))
  intro hCost
  have hBudget := realloc_outOfPlace_budget_eq oldSz request origBs bgt hCost
  have hRun := realloc_oop_complete h n sInit entry s0 γ tp brkStart oldData (origBs ++ tailBs)
    bgt ivs request (by rwa [hFull]) hreq hpc hrun hAl hSp hAl0 hCS h19 h21
    (by rwa [hFull]) hcl hf hcost hcount hcon hcov hmap
  rw [hFull, hBudget] at hRun
  refine SepWP.mono hRun ?_
  rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, hQ⟩
  refine ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f,
    Entails.trans hQ ?_⟩
  apply Entails.pure_left; intro hNo
  apply Entails.pure_right hNo
  apply Entails.trans (Q := stackFrame entry 800 ∗
    MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
      (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
    (MallocngBlockTokenK γ data request 0 ∗
      ((data ↦ₛ (origBs ++ tailBs).take request) ∗
        memRegion (data + BitVec.ofNat 64 ((origBs ++ tailBs).take request).length)
          (request - ((origBs ++ tailBs).take request).length)))) (by sep_entail)
  apply sepConj_mono_right
  apply sepConj_mono_right
  have hWF : (MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request) :=
    ⟨hw.1, hw.2.1, by have := hw.2.2.1; omega, by simp only [List.length_take]; omega⟩
  apply Entails.pure_right hWF
  exact sepConj_mono (tierCMalloc_tokenK0_tight γ data request)
    (copied_prefix data origBs tailBs request hreq64)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
