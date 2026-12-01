module
public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- After the last growth the reviewed token and original loop ownership
follow from the stronger tight16 allocation without losing initialized bytes. -/
theorem nestedChildLoopMemoryTight_to_old [RlpTierCHeapPlaced] (γ : GhostName)
    (sp p data : BitVec 64) (capacity : Nat) (bs : List (BitVec 8)) (bytes : List UInt8)
    (hwf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (capacity, bs)) :
    nestedChildLoopMemoryTight γ sp p data capacity bs bytes ⊢
      nestedChildLoopMemory mallocngIface γ sp p data capacity bs bytes := by
  unfold nestedChildLoopMemoryTight nestedChildLoopMemory nestedChildGrowOld
  by_cases hz : capacity = 0
  · simp only [hz, ↓reduceIte]
    exact Entails.refl _
  · simp only [hz, ↓reduceIte, pure_sepConj_of_true (hwf hz)]
    have ht := mallocngTightBlock_to_token γ data capacity 16
    simp only [MallocngInitBlock, MallocngTightInitBlock, sepConj_assoc]
    repeat' (first | exact Entails.refl _ | apply sepConj_mono ht | apply sepConj_mono_right)

/-- Arbitrarily many actual child iterations from any current allocation,
including the empty RawVec. Every first/repeated growth, owned initialized
prefix, exact push capacity and allocation history is composed. Success wire
shape will be derived from the reviewed model by the caller. -/
theorem nestedChild_growing_prefix_funded_post [RlpTierCHeapPlaced]
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (baseBudget : MallocngBudget)
    (values suffix : List UInt8) (s0 : State) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hroom : bs.length ≤ capacity)
    (hshape : capacity ≤ 2 * bs.length + 8) (htotal : bs.length + values.length ≤ limit)
    (hwf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (capacity, bs))
    (hb : (heapU8WireList values ++ suffix).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ suffix).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hlimit : limit ≤ n)
    (hBudget : HeapBudgetPost { h with budget := baseBudget } limit capacity b)
    (hzBudget : capacity = 0 → b = baseBudget)
    (hbaseCount : heapPeakCount { h with budget := baseBudget } ≤ tierCPeakCount h n)
    (hbaseCost : heapPeakCost { h with budget := baseBudget } limit ≤ tierCPeakCost h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let cap' := nestedChildRunCapacity capacity bs.length values.length
    let b' := nestedChildRunBudget capacity bs values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if suffix.length = 0 then 596#64 else 400#64)) s0
      (nestedChildLoopMemoryTight γ s0.sp p data capacity bs (heapU8WireList values ++ suffix) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 suffix.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + values.length) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ∃ data' : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data' (cap', bs ++ values.map UInt8.toBitVec) ∧
          (Q ⊢ nestedChildLoopMemory mallocngIface γ s0.sp
            (p + BitVec.ofNat 64 (heapU8WireList values).length) data' cap' (bs ++ values.map UInt8.toBitVec) suffix ∗
            pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            MallocngPostEnv mallocngIface γ A tp brkStart b' ivs s0 sf))
      := by
  dsimp only
  have hp := nestedChild_growing_prefix_funded h n limit sInit γ baseBudget values suffix s0 p data tp brkStart
    capacity bs b ivs hne hroom hshape htotal hwf hb hpc hrun hsp hx8 hx22 hx0 hcl hfit hlimit
    hBudget hzBudget hbaseCount hbaseCost hconserve hcover hmapped
  dsimp only at hp
  refine SepWP.mono hp ?_
  rintro sf Q _ _ ⟨h8f, h22f, h0f, hstablef, hconf, roots, hcovf, hmapf, hno, data', hwff, hQ⟩
  refine ⟨h8f, h22f, h0f, hstablef, data', hwff, Entails.trans hQ ?_⟩
  have hMemory := nestedChildLoopMemoryTight_to_old γ s0.sp
    (p + BitVec.ofNat 64 (heapU8WireList values).length) data'
    (nestedChildRunCapacity capacity bs.length values.length) (bs ++ values.map UInt8.toBitVec) suffix
    (fun _ => hwff)
  have hEnv : MallocngEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedChildRunBudget capacity bs values b) roots sf ⊢
      MallocngPostEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedChildRunBudget capacity bs values b) ivs s0 sf := by
    unfold MallocngPostEnv
    exact Entails.sepExists_right roots (Entails.pure_right hno (Entails.refl _))
  exact sepConj_mono hMemory (sepConj_mono_right hEnv)

end CaseStudies.AlloyRlp.Proofs
