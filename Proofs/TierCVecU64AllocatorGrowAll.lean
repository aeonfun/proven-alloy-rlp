module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64GrowthDomain

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def tierCU64GrowBudget (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then mallocngAllocBudget true 32 b else
    mallocngReallocBudget true (some (8 * capacity, bytes)) (8 * max (2 * capacity) 4) b

def tierCU64GrowRequest (capacity : Nat) : Nat :=
  if capacity = 0 then 32 else 8 * max (2 * capacity) 4 + MaxAlignedAllocAlign

def tierCU64GrowOld (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (capacity : Nat) (bytes : List (BitVec 8)) : SepProp :=
  if capacity = 0 then emp else
    ⌜(MallocngInitBlock J γ).pureWf data (8 * capacity, bytes)⌝ ∗
      (MallocngInitBlock J γ).interp data (8 * capacity, bytes)

/-- One complete word-vector growth, including zero-capacity first allocation
and arbitrary repeated reallocations, against the real grow_one/finish_grow
machine code. Every initialized word byte is preserved; other allocations
remain framed. All numeric growth guards follow from the original reviewed
resource envelope and the internal full-vector count bound. -/
theorem tierCVecU64_grow_all_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 8 * capacity)
    (hpc : s0.pc = nestedPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC7.rebase nestedPl7.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (oldData, 8 * capacity, bytes))
        (tierCU64GrowRequest capacity) s0 sf⌝) := by
  dsimp only
  have hnum := tierCVecU64_grow_funding_resources h n capacity sInit hfit hcount
  by_cases hz : capacity = 0
  · subst capacity
    have he : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    subst bytes
    have hg := tierCVecU64_grow_malloc_resources hAlloc γ s0 vec oldData tp brkStart b ivs
      hpc hrun hsp hx0 hcl
    dsimp only at hg
    simpa only [tierCU64GrowOld, tierCU64GrowBudget, tierCU64GrowRequest,
      ↓reduceIte, Nat.mul_zero, Nat.zero_max, Nat.reduceMul,
      MallocngInitBlock, pointsToBytes_nil, sepConj_emp, emp_sepConj,
      List.length_nil, BitVec.add_zero, Nat.sub_zero] using hg
  · have hpos : 0 < capacity := by omega
    have hkept : bytes.take (8 * max (2 * capacity) 4) = bytes :=
      List.take_of_length_le (by omega)
    have hg := tierCVecU64_grow_realloc_resources hAlloc γ s0 vec oldData tp brkStart capacity bytes b ivs
      hpos hnum.1 hnum.2.2.2 hpc hrun hsp hx0 hcl
    dsimp only at hg
    rw [hkept] at hg
    simp only [tierCU64GrowOld, tierCU64GrowBudget, tierCU64GrowRequest, hz, ↓reduceIte]
    refine SepWP.mono (SepWP.weaken_pre (by sep_entail) hg) ?_ (fun _ _ _ ho => ho)
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, _, hacc, hQ⟩
    exact ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, hacc, hQ⟩

/-- Existing outcome obtained by forgetting the reached call resources. -/
theorem tierCVecU64_grow_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 8 * capacity)
    (hpc : s0.pc = nestedPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC7.rebase nestedPl7.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (tierCU64GrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_grow_all_resources hAlloc γ h n sInit s0 vec oldData tp brkStart capacity bytes b ivs hfit hcount hlen hpc hrun hsp hx0 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
