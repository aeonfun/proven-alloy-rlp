module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodedLayout

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual outer growth and descriptor insertion expressed in the exact
recursive decoded-child ownership used by the outer loop and error cleanup.
The first malloc and repeated realloc paths share this one continuation. -/
theorem nestedVec_grow_insert_decoded_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (children : List (List UInt8 × TierCAllocation)) (values : List UInt8) (a : TierCAllocation)
    (p oldData tp brkStart : BitVec 64) (remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hcount : children.length ≤ n) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcountB : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * children.length) 4
    let budget := nestedOuterGrowBudget children.length (nestedDecodedRustBytes children) b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p oldData children.length children.length remaining ∗
        nestedDecodedChildren mallocngIface γ oldData children ∗
        nestedDecodedOuterTight γ oldData children.length children.length ∗
        nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (children.length + 1) remaining ∗
            nestedDecodedChildren mallocngIface γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuterTight γ data newCapacity (children.length + 1) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngEnv mallocngIface γ A tp brkStart budget roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      := by
  dsimp only
  apply TierCRealloc.sepWP_pure_of_sat
    (φ := children.length ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData
      (24 * children.length, nestedDecodedRustBytes children)) (fun R hm => by
      have hh := nestedDecodedOuterTight_pure γ oldData children children.length (Nat.le_refl _)
      have hp : s0.mem ⊨
          (nestedDecodedChildren mallocngIface γ oldData children ∗
            nestedDecodedOuterTight γ oldData children.length children.length) ∗
          (nestedVecLoopLocals s0.sp p oldData children.length children.length remaining ∗
            nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
              (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗ R) := Satisfies.mono (by sep_entail) hm
      have hp' := Satisfies.mono (sepConj_mono_left hh) hp
      rw [sepConj_assoc, satisfies_pure_sepConj] at hp'
      exact hp'.1)
  intro hWf
  have hg := nestedVec_grow_insert_funded γ h n sInit s0 values a p oldData tp brkStart
    children.length remaining (nestedDecodedRustBytes children) b ivs hfit hcount hWf
    (nestedDecodedRustBytes_length children) hb hpc hrun hsp hx20 hx23 hx24 hx25 hx26 hcl hcost hcountB hconserve hcover hmapped
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hg
    (F := nestedDecodedTokens mallocngIface γ (children ++ [(values, a)])))) ?_
  · rw [nestedDecodedTokens_append]
    simp only [nestedDecodedTokens, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sepConj_emp]
    have he := nestedDecodedOuter_growth_tight γ oldData children children.length (Nat.le_refl _)
    apply Entails.trans (Q := nestedVecLoopLocals s0.sp p oldData children.length children.length remaining ∗
      (nestedDecodedChildren mallocngIface γ oldData children ∗ nestedDecodedOuterTight γ oldData children.length children.length) ∗
      nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (by sep_entail)
    rw [he]
    by_cases hz : children.length = 0
    · simp only [hz, ↓reduceIte]
      unfold nestedDecodedTokens
      sep_entail
    · simp only [hz, ↓reduceIte, pure_sepConj_of_true (hWf hz)]
      unfold nestedDecodedTokens
      sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h24f, hstable, hconf, roots, hcovf, hmapf, hno, data, hwf, hR⟩, hframe⟩
    refine ⟨h24f, hstable, hconf, roots, hcovf, hmapf, hno, data, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    have hpos : max (2 * children.length) 4 ≠ 0 := by omega
    have hsize : (children ++ [(values, a)]).length ≤ max (2 * children.length) 4 := by simp; omega
    have he := nestedDecodedOuter_growth_tight γ data (children ++ [(values, a)])
      (max (2 * children.length) 4) hsize
    rw [nestedDecodedRustBytes_append] at he
    have hmem : (MallocngTightInitBlock γ 16).interp data
          (24 * max (2 * children.length) 4, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
          nestedDecodedTokens mallocngIface γ (children ++ [(values, a)]) ⊢
        nestedDecodedChildren mallocngIface γ data (children ++ [(values, a)]) ∗
          nestedDecodedOuterTight γ data (max (2 * children.length) 4) (children.length + 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at he
      rw [he]
      simp only [hpos, ↓reduceIte]
      apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
      try dsimp only [MallocngTightInitBlock]
      simp only [List.length_append]
      sep_entail
    apply Entails.trans (Q :=
      ((MallocngTightInitBlock γ 16).interp data
        (24 * max (2 * children.length) 4, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
        nestedDecodedTokens mallocngIface γ (children ++ [(values, a)])) ∗
        nestedVecLoopLocals s0.sp p data (max (2 * children.length) 4) (children.length + 1) remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedOuterGrowBudget children.length (nestedDecodedRustBytes children) b) roots sf ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (by dsimp only [MallocngTightInitBlock]; sep_entail)
    apply Entails.trans (sepConj_mono_left hmem)
    sep_entail

end CaseStudies.AlloyRlp.Proofs
