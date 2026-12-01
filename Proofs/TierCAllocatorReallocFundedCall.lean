module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocWrapperFunded

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc

/-- Complete funded stock realloc in an actual caller with standard SVC
and no hooks. Uses the original realloc wrapper and complete implementation,
retaining exact initialized bytes/tight16 token/current resource roots. -/
theorem tierCAllocator_realloc_funded_call [RlpTierCHeapPlaced]
    (P : Program) (hNoHooks : ∀ pc, P.externAt? pc = none) (hSvc : P.svc = Syscall.standard)
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (oldSz, origBs))
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocWrapPl30.base) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = oldData) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 request)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp oldData (oldSz, origBs) ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
            stackFrameAt s0.sp mallocngStackBytes ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (request, origBs.take request))) := by
  have hRun := realloc_wrapper_funded h n sInit s0 γ tp brkStart oldData oldSz origBs hWf
    bgt ivs request hreq hpc hrun hAl h0 h1 hcl hf hcost hcount hcon hcov hmap
  exact SepWP.of_sameHooks (P := P)
    (Q := tierCReallocWrapPC30.rebase tierCReallocWrapPl30.base (fun _ => none))
    (by intro pc; simp only [tierCReallocWrapPC30, PlacedLib.externAt?_program_rebase_none, hNoHooks pc])
    hSvc.symm ((hcl 30 (by decide)).of_base_code rfl rfl) hRun

end CaseStudies.AlloyRlp.Proofs
