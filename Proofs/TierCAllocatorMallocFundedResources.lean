module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocPostEnv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete funded real malloc call in any actual caller program with the
standard syscall handler. Original caller resources supply the concrete
model; the initialized bytes, generic block token, exact next environment,
full1024byte caller scratch, ABI and physical reserve are returned.
Global physical/RW/mapping invariants index the exact returned environment.
No allocator, model, success or recursive-body premise is used. -/
theorem tierCAllocatorVm_malloc_funded_resources [RlpTierCHeapPlaced]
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
        (Q ⊢ ∃∗ bs : List (BitVec 8),
          ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧ bs.length = req ∧
            MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
          MallocngBlockToken γ (sf.readReg64 .x0) req ∗ ((sf.readReg64 .x0) ↦ₛ bs) ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
            (mallocngAllocBudget true req b) roots sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  have hStack : stackFrameAt s0.sp mallocngStackBytes =
      stackFrame s0 704 ∗ memRegion (s0.sp - 1024#64) 320 := by
    rw [stackFrameAt_eq_memRegion s0.sp mallocngStackBytes (by decide)]
    simp only [mallocngStackBytes, stackFrame]
    rw [memRegion_split (s0.sp - 1024#64) 320 704 (by decide)]
    rw [show s0.sp - 1024#64 + 320#64 = s0.sp - 704#64 by bv_omega]
    exact sepConj_comm _ _
  have hRun := tierCAllocatorVm_malloc_env_resources h n sInit s0 γ tp brkStart b ivs req hreq hx0
    hpc hrun hal hcl hf hcost hcount hconserve hcover hmapped
  have hCall := SepWP.of_sameHooks (P := P)
    (Q := tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
    (by intro pc; simp only [tierCStockMallocPC22, PlacedLib.externAt?_program_rebase_none, hNoHooks pc])
    hSvc.symm ((hcl 22 (by decide)).of_base_code rfl rfl) hRun
  refine SepWP.weaken_pre (by rw [hStack]; sep_entail)
    (SepWP.mono (heapVecU8_frame hCall (F := memRegion (s0.sp - 1024#64) 320)) ?_)
  rintro sf Q _ _ ⟨Q0, ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hBody⟩, hQ⟩
  refine ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, Entails.trans hQ ?_⟩
  apply Entails.trans (sepConj_mono_left (Entails.trans hBody
    (tierCAllocatorMallocSuccessRoots_postEnv γ tp brkStart b ivs req s0 sf roots)))
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro bs
  simp only [sepConj_assoc]
  apply Entails.pure_left
  intro hPure
  apply Entails.sepExists_right bs
  apply Entails.pure_right hPure
  rw [hStack]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
