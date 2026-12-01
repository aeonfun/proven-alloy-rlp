module
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedGrow
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedReallocGrow
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorGrowAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- One complete real outer-vector growth at every capacity: first malloc or
arbitrary repeated realloc. All initialized bytes and tight16 ownership are
retained, and the returned heap and resource facts use exactly the same
current roots. Numeric guards follow from the reviewed input envelope. -/
theorem nestedOuter_grow_all_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8))
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (24 * capacity, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcapacity : capacity ≤ n) (hlen : oldBs.length ≤ 24 * capacity)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (24 * capacity, oldBs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
          (24 * max (2 * capacity) 4, oldBs) ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data
              (24 * max (2 * capacity) 4, oldBs) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedOuterGrowBudget capacity oldBs b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hnum := nestedOuter_grow_resources_refined h n capacity sInit hfit hcapacity
  by_cases hz : capacity = 0
  · subst capacity
    have he : oldBs = [] := List.length_eq_zero_iff.mp (by omega)
    subst oldBs
    have hg := nestedOuter_grow_malloc_funded h n sInit γ s0 vec oldData tp brkStart b ivs
      hpc hrun hsp hx0 hcl hfit hcost hcount hconserve hcover hmapped
    simp only [Nat.mul_zero, Nat.zero_max, Nat.reduceMul, nestedOuterGrowBudget, ↓reduceIte,
      emp_sepConj]
    refine SepWP.mono hg ?_
    rintro sf Q _ _ ⟨hspf, hcsf, hlrf, hprocf, hconf, hresf, roots, hcovf, hmapf, hno,
      data, hne, halign, hwrap, hQ⟩
    refine ⟨hspf, hcsf, hlrf, hprocf, hconf, hresf, roots, hcovf, hmapf, hno,
      data, ⟨hne, halign, hwrap, by simp⟩, Entails.trans hQ ?_⟩
    apply sepConj_mono_right; apply sepConj_mono_right
    apply sepConj_mono_right; apply sepConj_mono_right
    apply sepConj_mono_left
    simpa only [MallocngTightInitBlock, List.length_nil, pointsToBytes_nil,
      emp_sepConj, BitVec.add_zero, Nat.sub_zero] using
      (sepConj_mono_left (tierCMalloc_tokenK0_tight γ data 96) (Q := memRegion data 96))
  · have hkept : oldBs.take (24 * max (2 * capacity) 4) = oldBs := List.take_of_length_le (by omega)
    have hg := nestedOuter_grow_realloc_funded h n sInit γ s0 vec oldData tp brkStart capacity oldBs
      (hWf hz) b ivs (by omega) hnum.1 hnum.2.2.1 hpc hrun hsp hx0 hcl
      hfit hcost hcount hconserve hcover hmapped
    dsimp only at hg
    rw [hkept] at hg
    simpa only [nestedOuterGrowBudget, hz, ↓reduceIte] using hg

end CaseStudies.AlloyRlp.Proofs
