module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOwnedFunded

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCReallocWrapMpl [RlpTierCHeapPlaced] := nestedMpl
gen_block_fetches tierCReallocWrap 30 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]

@[simp, arm64_norm, wp_norm] theorem realloc_wrapper_target [RlpTierCHeapPlaced] :
    tierCReallocWrapPl30.base + (tierCReallocWrapPl30.ρ "__libc_realloc" -
      tierCReallocWrapPl30.base) = tierCReallocPl31.base := by
  have hl : lookupBlockSym "__libc_realloc" alloyRlpTierCHeapMultiLib.blocks = some (31, 0) := by decide
  have he : tierCReallocWrapPl30.ρ "__libc_realloc" = tierCReallocPl31.base := by
    simp [tierCReallocWrapPl30, tierCReallocPl31, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- Actual public stock realloc tail branch preserves every caller resource. -/
theorem realloc_wrapper_enter [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCReallocWrapPl30.base) (hrun : s0.status = .Running) :
    SepWP (tierCReallocWrapPC30.rebase tierCReallocWrapPl30.base (fun _ => none))
      tierCReallocPl31.base s0 emp
      (sepPost (fun sf => sf = s0.setPC tierCReallocPl31.base) emp) := by
  wp_step
  wp_done

/-- Complete real public realloc wrapper/implementation, retaining all1024
caller scratch and exact initialized ownership/current environment/resources.
No allocator premise or independent live-model premise. -/
theorem realloc_wrapper_funded [RlpTierCHeapPlaced]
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
    SepWP (tierCReallocWrapPC30.rebase tierCReallocWrapPl30.base (fun _ => none)) (s0.readReg64 .lr) s0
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
  have hStack : stackFrameAt s0.sp mallocngStackBytes =
      stackFrame s0 800 ∗ memRegion (s0.sp - 1024#64) 224 := by
    rw [stackFrameAt_eq_memRegion s0.sp mallocngStackBytes (by decide)]
    simp only [mallocngStackBytes, stackFrame]
    rw [memRegion_split (s0.sp - 1024#64) 224 800 (by decide)]
    rw [show s0.sp - 1024#64 + 224#64 = s0.sp - 800#64 by bv_omega]
    exact sepConj_comm _ _
  refine SepWP.bind_sepPost (realloc_wrapper_enter s0 hpc hrun)
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm heq
  subst sm
  simp only [emp_sepConj]
  apply MultiPlacedLib.sepWP_of_other_block (i := 30) (j := 31)
    (s := s0.setPC tierCReallocPl31.base) (by decide) hcl
  have hRun := realloc_owned_funded h n sInit (s0.setPC tierCReallocPl31.base) γ tp brkStart oldData oldSz
    origBs hWf bgt ivs request hreq rfl hrun hAl h0 h1 hcl hf hcost hcount hcon hcov hmap
  refine SepWP.weaken_pre ?_ (SepWP.mono (heapVecU8_frame hRun
    (F := memRegion (s0.sp - 1024#64) 224)) ?_)
  · rw [hStack]
    simp only [MallocngEnv, stackFrame, arm64_norm]
    sep_entail
  · rintro sf Q _ _ ⟨Qb, ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, hQb⟩, hQ⟩
    refine ⟨hspf, hcsf, hprocf, hconf, hresf, roots, hcovf, hmapf, data, hw, h0f, ?_⟩
    apply Entails.trans hQ (Entails.trans (sepConj_mono_left hQb) ?_)
    simp only [sepConj_assoc, arm64_norm]
    apply Entails.pure_left; intro hNo
    apply Entails.pure_right hNo
    rw [hStack]
    simp only [stackFrame, arm64_norm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
