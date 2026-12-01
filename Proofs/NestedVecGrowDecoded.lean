module

public import CaseStudies.AlloyRlp.Proofs.NestedVecGrowInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedDecodedRustBytes_append (xs ys : List (List UInt8 × TierCAllocation)) :
    nestedDecodedRustBytes (xs ++ ys) = nestedDecodedRustBytes xs ++ nestedDecodedRustBytes ys := by
  simp [nestedDecodedRustBytes]

theorem nestedDecodedTokens_append (J : MallocngIface) (γ : GhostName)
    (xs ys : List (List UInt8 × TierCAllocation)) :
    nestedDecodedTokens J γ (xs ++ ys) = nestedDecodedTokens J γ xs ∗ nestedDecodedTokens J γ ys := by
  induction xs with
  | nil => simp [nestedDecodedTokens, sepAll]
  | cons x xs ih =>
    simpa only [nestedDecodedTokens, List.cons_append, List.map_cons, sepAll_cons,
      sepConj_assoc] using congrArg (fun P =>
        nestedChildGrowOld J γ x.2.data x.2.capacity (x.1.map UInt8.toBitVec) ∗ P) ih

/-- Actual outer growth and descriptor insertion expressed in the exact
recursive decoded-child ownership used by the outer loop and error cleanup.
The first malloc and repeated realloc paths share this one continuation. -/
theorem nestedVec_grow_insert_decoded [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (children : List (List UInt8 × TierCAllocation)) (values : List UInt8) (a : TierCAllocation)
    (p oldData tp brkStart : BitVec 64) (remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : children.length ≤ n) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * children.length) 4
    let budget := nestedOuterGrowBudget children.length (nestedDecodedRustBytes children) b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p oldData children.length children.length remaining ∗
        nestedDecodedChildren J γ oldData children ∗
        nestedDecodedOuter J γ oldData children.length children.length ∗
        nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ ∃ data : BitVec 64,
          MallocngCallAccounting 16 (MallocngStepBound (nestedOuterGrowRequest children.length) b.peakCount) s0 sf ∧
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (children.length + 1) remaining ∗
            nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuter J γ data newCapacity (children.length + 1) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedOuterGrowRequest children.length) b.peakCount s0 sf⌝) := by
  dsimp only
  have hg := nestedVec_grow_insert hAlloc γ h n sInit s0 values a p oldData tp brkStart
    children.length remaining (nestedDecodedRustBytes children) b ivs hfit hcount
    (nestedDecodedRustBytes_length children) hb hpc hrun hsp hx20 hx23 hx24 hx25 hx26 hcl
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hg
    (F := nestedDecodedTokens J γ (children ++ [(values, a)])))) ?_
  · rw [nestedDecodedTokens_append]
    simp only [nestedDecodedTokens, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sepConj_emp]
    have he := nestedDecodedOuter_growth J γ oldData children children.length (Nat.le_refl _)
    apply Entails.trans (Q := nestedVecLoopLocals s0.sp p oldData children.length children.length remaining ∗
      (nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData children.length children.length) ∗
      nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (by sep_entail)
    rw [he]
    unfold nestedDecodedTokens
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h24f, hstable, data, hwf, haccount, hR⟩, hframe⟩
    refine ⟨h24f, hstable, data, haccount, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    have hpos : max (2 * children.length) 4 ≠ 0 := by omega
    have hsize : (children ++ [(values, a)]).length ≤ max (2 * children.length) 4 := by simp; omega
    have he := nestedDecodedOuter_growth J γ data (children ++ [(values, a)])
      (max (2 * children.length) 4) hsize
    rw [nestedDecodedRustBytes_append] at he
    have hmem : (MallocngInitBlock J γ).interp data
          (24 * max (2 * children.length) 4, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
          nestedDecodedTokens J γ (children ++ [(values, a)]) ⊢
        nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
          nestedDecodedOuter J γ data (max (2 * children.length) 4) (children.length + 1) := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at he
      rw [he]
      simp only [nestedOuterGrowOld, hpos, ↓reduceIte]
      apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
      try dsimp only [MallocngInitBlock]
      sep_entail
    apply Entails.trans (Q :=
      ((MallocngInitBlock J γ).interp data
        (24 * max (2 * children.length) 4, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
        nestedDecodedTokens J γ (children ++ [(values, a)])) ∗
        nestedVecLoopLocals s0.sp p data (max (2 * children.length) 4) (children.length + 1) remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedOuterGrowBudget children.length (nestedDecodedRustBytes children) b) ivs s0 sf ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (by dsimp only [MallocngInitBlock]; sep_entail)
    apply Entails.trans (sepConj_mono_left hmem)
    sep_entail

end CaseStudies.AlloyRlp.Proofs
