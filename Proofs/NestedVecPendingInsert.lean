module

public import CaseStudies.AlloyRlp.Proofs.NestedVecPendingDecoded

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedVecNextCapacity (capacity used : Nat) : Nat :=
  if used < capacity then capacity else max (2 * capacity) 4

def nestedVecNextBudget (capacity : Nat) (children : List (List UInt8 × TierCAllocation))
    (b : MallocngBudget) : MallocngBudget :=
  if children.length < capacity then b else
    nestedOuterGrowBudget capacity (nestedDecodedRustBytes children) b

/-- Every pending outer descriptor is inserted by the actual fitting or real
malloc/realloc path. The exact capacity, allocation history, child storage and
spare outer rows share one invariant, including an initially empty RawVec. -/
theorem nestedVec_pending_insert [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (children : List (List UInt8 × TierCAllocation)) (values : List UInt8) (a : TierCAllocation)
    (p oldData tp brkStart : BitVec 64) (capacity remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : children.length ≤ n)
    (hroom : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + (if children.length = capacity then 440#64 else 364#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := nestedVecNextCapacity capacity children.length
    let budget := nestedVecNextBudget capacity children b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p oldData capacity children.length remaining ∗
        nestedDecodedChildren J γ oldData children ∗
        nestedDecodedOuter J γ oldData capacity children.length ∗
        nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ ∃ data : BitVec 64,
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (children.length + 1) remaining ∗
            nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuter J γ data newCapacity (children.length + 1) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedOuterGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  by_cases he : children.length = capacity
  · subst capacity
    simp only [↓reduceIte] at hpc
    have hg := nestedVec_grow_insert_decoded hAlloc γ h n sInit s0 children values a
      p oldData tp brkStart remaining b ivs hfit hcount hb hpc hrun hsp hx20 hx23 hx24 hx25 hx26 hcl
    refine SepWP.mono hg ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h24f, hstable, data, _, hQ⟩
    simpa only [nestedVecNextCapacity, nestedVecNextBudget, Nat.lt_irrefl, ↓reduceIte] using
      And.intro h24f (And.intro hstable (Exists.intro data hQ))
  · have hr : children.length < capacity := by omega
    simp only [he, ↓reduceIte] at hpc
    simp only [nestedVecNextCapacity, nestedVecNextBudget, hr, ↓reduceIte]
    have hp := nestedVec_pending_push_decoded J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) s0 s0
      children values a p oldData tp brkStart capacity remaining b ivs hr hcap hb
      hpc hrun hsp hx20 hx23 hx24 hx25 hx26
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hp
      (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · have henv := heapVecU8_env_to_post J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 s0 (by simp [MallocngProcPreserved]) rfl rfl
      apply Entails.trans (Q :=
        (nestedVecLoopLocals s0.sp p oldData capacity children.length remaining ∗
          nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length ∗
          nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0) (by sep_entail)
      apply Entails.trans (sepConj_mono_right henv)
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨_, ⟨h24f, hstable, _, hR⟩, hframe⟩
      refine ⟨h24f, hstable, oldData, Entails.trans hframe ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      sep_entail

end CaseStudies.AlloyRlp.Proofs
