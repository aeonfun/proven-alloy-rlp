module

public import CaseStudies.AlloyRlp.Proofs.NestedVecGrowthDomain

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedOuterGrowBudget (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then mallocngAllocBudget true 96 b else
    mallocngReallocBudget true (some (24 * capacity, bytes)) (24 * max (2 * capacity) 4) b

def nestedOuterGrowRequest (capacity : Nat) : Nat :=
  if capacity = 0 then 96 else 24 * max (2 * capacity) 4 + MaxAlignedAllocAlign

def nestedOuterGrowOld (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (capacity : Nat) (bytes : List (BitVec 8)) : SepProp :=
  if capacity = 0 then emp else
    ⌜(MallocngInitBlock J γ).pureWf data (24 * capacity, bytes)⌝ ∗
      (MallocngInitBlock J γ).interp data (24 * capacity, bytes)

/-- One complete descriptor growth, including zero-capacity first allocation
and arbitrary repeated reallocations, against the real grow_one/finish_grow
machine code. Every initialized descriptor byte is preserved; child blocks
remain framed. All numeric growth guards follow from the original reviewed
resource envelope and the internal full-vector count bound. -/
theorem nestedOuter_grow_all_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 24 * capacity)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        nestedOuterGrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (nestedOuterGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (oldData, 24 * capacity, bytes))
        (nestedOuterGrowRequest capacity) s0 sf⌝) := by
  dsimp only
  have hnum := nestedOuter_grow_resources h n capacity sInit hfit hcount
  by_cases hz : capacity = 0
  · subst capacity
    have he : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    subst bytes
    have hg := nestedOuter_grow_malloc_resources hAlloc γ s0 vec oldData tp brkStart b ivs
      hpc hrun hsp hx0 hcl
    dsimp only at hg
    simpa only [nestedOuterGrowOld, nestedOuterGrowBudget, nestedOuterGrowRequest,
      ↓reduceIte, Nat.mul_zero, Nat.zero_max, Nat.reduceMul,
      MallocngInitBlock, pointsToBytes_nil, sepConj_emp, emp_sepConj,
      List.length_nil, BitVec.add_zero, Nat.sub_zero] using hg
  · have hpos : 0 < capacity := by omega
    have hkept : bytes.take (24 * max (2 * capacity) 4) = bytes :=
      List.take_of_length_le (by omega)
    have hg := nestedOuter_grow_realloc_resources hAlloc γ s0 vec oldData tp brkStart capacity bytes b ivs
      hpos hnum.1 hnum.2.2.2 hpc hrun hsp hx0 hcl
    dsimp only at hg
    rw [hkept] at hg
    simp only [nestedOuterGrowOld, nestedOuterGrowBudget, nestedOuterGrowRequest, hz, ↓reduceIte]
    refine SepWP.mono (SepWP.weaken_pre (by sep_entail) hg) ?_ (fun _ _ _ ho => ho)
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, _, hacc, hQ⟩
    exact ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, hacc, hQ⟩

/-- Existing outcome obtained by forgetting the reached call resources. -/
theorem nestedOuter_grow_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 24 * capacity)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        nestedOuterGrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (nestedOuterGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedOuterGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedOuter_grow_all_resources hAlloc γ h n sInit s0 vec oldData tp brkStart capacity bytes b ivs hfit hcount hlen hpc hrun hsp hx0 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
