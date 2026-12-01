module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildSuccessCall
public import CaseStudies.AlloyRlp.Proofs.NestedVecChildSuccessInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A complete actual successful outer iteration from the child BL setup,
through arbitrary child allocation/growth and actual outer descriptor growth
if needed, to the loop backedge or success tail. Both possible internal OOM
alternatives retain an actual reachable stock-call witness from this entry. -/
theorem nestedVec_child_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (bytes values : List UInt8) (consumed : Nat) (ho : decodeVecU8 bytes = .ok (values, consumed))
    (children : List (List UInt8 × TierCAllocation)) (p oldData tp brkStart : BitVec 64)
    (capacity : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hchildren : children.length ≤ n)
    (hroom : children.length ≤ capacity) (hcap : 24 * capacity < 2^64)
    (hcount : bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := nestedVecNextCapacity capacity children.length
    let childBudget := nestedChildRunBudget 0 [] values b
    let budget := nestedVecNextBudget capacity children childBudget
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if bytes.length - consumed = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p oldData capacity children.length bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ ∃ (data childData : BitVec 64),
          let a : TierCAllocation := ⟨childData, tierCVecCapacity 8 0 values.length⟩
          (a.capacity = 0 → a.data = 1#64) ∧
          (Q ⊢ nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data newCapacity
              (children.length + 1) (bytes.length - consumed) ∗
            memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
            nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuter J γ data newCapacity (children.length + 1) ∗
            memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf))
      (fun sf => ⌜NestedChildLoopOom n s0 sf ∨
        NestedOuterGrowthOom (nestedOuterGrowRequest capacity) childBudget.peakCount s0 sf⌝) := by
  dsimp only
  have hnum := nestedChild_tierC_numeric h n sInit hfit
  have hc := nestedVec_child_success_call hAlloc γ n hnum.1 hnum.2 s0 bytes values consumed ho
    p tp brkStart b ivs hcount hb hpc hrun hsp hfp hcl
  dsimp only at hc
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 408#64) hcl
  refine SepWP.weaken_pre (by unfold nestedVecLoopLocals; sep_entail)
    (heapVecU8_seq_frame (F :=
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ oldData) ∗
      ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length)
      (SepWP.mono (heapVecU8_with_steps hc) (fun _ _ _ _ ht => ht) ?_) ?_)
  · intro sf Q hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨Or.inl hoom.1, hoom.2⟩
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hspm, hcsm, hprocm, childData, hzero, hQ⟩
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    wp_conv_pre =>
      unfold MallocngPostEnv
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim
    intro ivsm
    let a : TierCAllocation := ⟨childData, tierCVecCapacity 8 0 values.length⟩
    refine SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      ((nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) oldData capacity children.length (bytes.length - consumed) ∗
        nestedChildOk (s0.sp + 48#64) a.data a.capacity values.length ∗
        nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length ∗
        nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivsm sm ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        inputBytes p bytes ∗ memRegion (s0.sp - 1248#64) 112)) ?_ ?_
    · apply Entails.trans (Q :=
        (memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
        (⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗ inputBytes p bytes ∗
          nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) oldData capacity children.length (bytes.length - consumed) ∗
          nestedChildOk (s0.sp + 48#64) a.data a.capacity values.length ∗
          nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length ∗
          nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivsm sm))
        (by unfold nestedVecLoopLocals a; sep_entail)
      rw [nestedVec_child_growth_scratch]
      sep_entail
    · apply SepWP.pure_elim
      intro hno
      apply SepWP.done hpcm hrunm
      intro hclm
      have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
      have h20m : sm.readReg64 .x20 = 24#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
      have ht := nestedVec_child_success_insert hAlloc γ h n sInit sm children values a
        (p + BitVec.ofNat 64 consumed) oldData tp brkStart capacity (bytes.length - consumed)
        (nestedChildRunBudget 0 [] values b) ivsm hfit hchildren hroom hcap (by omega) hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp) hfpm h20m hclm
      dsimp only at ht
      refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
        (F := inputBytes p bytes ∗ memRegion (s0.sp - 1248#64) 112))) ?_ ?_
      · rw [hspm]
        exact Entails.refl _
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨_, ⟨h24f, hstablef, data, hR⟩, hframe⟩
        have hstable : nestedVecLoopStable s0 sf := by
          unfold nestedVecLoopStable CalleeSavedPreserved MallocngProcPreserved at *
          simp_all
        refine ⟨h24f, hstable, data, childData, hzero, Entails.trans hframe ?_⟩
        apply Entails.trans (sepConj_mono_left hR)
        have henv := heapVecU8_postEnv_trans J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (nestedVecNextBudget capacity children (nestedChildRunBudget 0 [] values b)) ivs ivsm s0 sm sf hno
        rw [hspm]
        apply Entails.trans (Q :=
          (nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data (nestedVecNextCapacity capacity children.length)
            (children.length + 1) (bytes.length - consumed) ∗ memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
            nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuter J γ data (nestedVecNextCapacity capacity children.length) (children.length + 1) ∗
            ((memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
              stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗ memRegion (s0.sp - 1248#64) 112)) ∗
            MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
              (tierCAllocatorPlacement nestedMpl))) tp brkStart
              (nestedVecNextBudget capacity children (nestedChildRunBudget 0 [] values b)) ivsm sm sf)
          (by sep_entail)
        apply Entails.trans (sepConj_mono_right henv)
        rw [← nestedVec_child_growth_scratch]
        unfold a
        sep_entail
      · intro sf R hs hoom
        simp only [satisfies_pure_sepConj] at hoom ⊢
        exact ⟨Or.inr (nestedOuterGrowthOom_prefix
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1), hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
