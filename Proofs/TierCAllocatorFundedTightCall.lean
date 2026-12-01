module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocTightResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Funded real malloc in caller form, with its exact roots and usable zero-overhead block ownership. -/
theorem tierCAllocator_malloc_funded_tight_call [RlpTierCHeapPlaced]
    (P : Program) (hNoHooks : ∀ pc, P.externAt? pc = none) (hSvc : P.svc = Syscall.standard)
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP P
      (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧
            MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
          MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ memRegion (sf.readReg64 .x0) req ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
            (mallocngAllocBudget true req b) roots sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  have hp := tierCAllocatorVm_malloc_funded_tight_resources P hNoHooks hSvc h n sInit s0 γ tp brkStart
    b ivs req hreq hx0 hpc hrun hal hcl hf hcost hcount hconserve hcover hmapped
  refine SepWP.mono hp ?_
  rintro sf Q _ _ ⟨roots, hsp, hcs, hproc, hcon, hreserve, hcov, hmap, hQ⟩
  refine ⟨roots, hsp, hcs, hproc, hcon, hreserve, hcov, hmap, Entails.trans hQ ?_⟩
  apply Entails.sepExists_elim
  intro bs
  apply Entails.pure_left
  rintro ⟨hwf, hlen, hno⟩
  apply Entails.pure_right ⟨hwf, hno⟩
  change _ ⊢ MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ _
  exact sepConj_mono_right (sepConj_mono_left
    (by simpa only [hlen] using pointsToBytes_entails_memRegion (sf.readReg64 .x0) bs))

end CaseStudies.AlloyRlp.Proofs
