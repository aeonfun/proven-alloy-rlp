module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowItem
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItemOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def tierCU64AppendNextCapacity (capacity used : Nat) : Nat :=
  if used < capacity then capacity else max (2 * capacity) 4

def tierCU64AppendNextBudget (capacity used : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) : MallocngBudget :=
  if used < capacity then b else tierCU64GrowBudget capacity bytes b

/-- A complete successful iteration of the distinct Tier C decode_append
body, for every reviewed successful u64 decode and every available capacity.
Zero capacity takes real malloc, full nonzero capacity takes real realloc,
and fitting capacity preserves its allocation. Original input, initialized
words, spare bytes, all helper scratch and exact heap budget return together.
The only allocator premise is the universal reviewed bundle. -/
theorem tierCVecU64_append_step_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (vec p data tp brkStart : BitVec 64) (capacity used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : used ≤ n)
    (hlen : bs.length = 8 * used) (hroom : used ≤ capacity) (hcap : 8 * capacity < 2^64)
    (hwf : capacity ≠ 0 → (MallocngInitBlock J γ).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let remaining := ((first :: tail).drop consumed).length
    let nextCapacity := tierCU64AppendNextCapacity capacity used
    let nextBudget := tierCU64AppendNextBudget capacity used bs b
    let stored := bs ++ unpack64 (BitVec.ofNat 64 value)
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p data capacity used (first :: tail).length ∗
        inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ data capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 used ∧ tierCU64AppendStable s0 sf ∧
        ∃ newData : BitVec 64, (MallocngInitBlock J γ).pureWf newData (8 * nextCapacity, stored) ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) newData
              nextCapacity (used + 1) remaining ∗ inputBytes p (first :: tail) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp newData (8 * nextCapacity, stored) ∗
            MallocngPostEnv J γ A tp brkStart nextBudget ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (data, 8 * capacity, bs))
        (tierCU64GrowRequest capacity) s0 sf⌝) := by
  dsimp only
  by_cases he : used = capacity
  · have hn : ¬used < capacity := by omega
    simp only [tierCU64AppendNextCapacity, tierCU64AppendNextBudget, hn, ↓reduceIte]
    have hg := tierCVecU64_append_full_item_resources hAlloc γ h n sInit s0 first tail value consumed
      vec p data tp brkStart capacity bs b ivs ho hfit (by omega) (by omega) hb
      hpc hrun hsp hx2 hx21 hx8 hcl
    refine SepWP.mono (SepWP.weaken_pre (by rw [he]; sep_entail) hg) ?_ (fun _ _ _ ho => ho)
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, hstable, newData, hwf', _, hQ⟩
    exact ⟨h8f, by simpa only [he] using h22f, hstable, newData, hwf', by simpa only [he] using hQ⟩
  · have hr : used < capacity := by omega
    have hp : capacity ≠ 0 := by omega
    simp only [tierCU64AppendNextCapacity, tierCU64AppendNextBudget, hr, ↓reduceIte]
    have hi := tierCVecU64_append_item_owned J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      s0 first tail value consumed vec p data tp brkStart capacity used bs b ivs
      ho hlen hr hcap (hwf hp) hb hpc hrun hsp hx2 hx8
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hi
      (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [tierCU64GrowOld, hp, ↓reduceIte]
      rw [pure_sepConj_of_true (hwf hp)]
      try dsimp only [MallocngInitBlock]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨Q, ⟨h8f, h22f, hstable, _, hwf', hQ⟩, hR⟩
      refine ⟨h8f, h22f, hstable, data, hwf', Entails.trans hR ?_⟩
      apply Entails.trans (sepConj_mono_left hQ)
      try dsimp only [MallocngInitBlock]
      sep_entail

/-- Existing outcome follows by forgetting the exact entry-resource witness. -/
theorem tierCVecU64_append_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (vec p data tp brkStart : BitVec 64) (capacity used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : used ≤ n)
    (hlen : bs.length = 8 * used) (hroom : used ≤ capacity) (hcap : 8 * capacity < 2^64)
    (hwf : capacity ≠ 0 → (MallocngInitBlock J γ).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let remaining := ((first :: tail).drop consumed).length
    let nextCapacity := tierCU64AppendNextCapacity capacity used
    let nextBudget := tierCU64AppendNextBudget capacity used bs b
    let stored := bs ++ unpack64 (BitVec.ofNat 64 value)
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p data capacity used (first :: tail).length ∗
        inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ data capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 used ∧ tierCU64AppendStable s0 sf ∧
        ∃ newData : BitVec 64, (MallocngInitBlock J γ).pureWf newData (8 * nextCapacity, stored) ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) newData
              nextCapacity (used + 1) remaining ∗ inputBytes p (first :: tail) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp newData (8 * nextCapacity, stored) ∗
            MallocngPostEnv J γ A tp brkStart nextBudget ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (tierCU64GrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_step_resources hAlloc γ h n sInit s0 first tail value consumed vec p data tp brkStart capacity used bs b ivs ho hfit hcount hlen hroom hcap hwf hb hpc hrun hsp hx2 hx21 hx8 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
