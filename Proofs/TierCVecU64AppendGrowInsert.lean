module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowCall
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendAfterGrow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual full-capacity u64 insertion: the real grow-one BL,
first malloc/repeated realloc, both saved frames, RawVec rewrite, resumption
and pending word store. All prior initialized bytes survive;
other allocations may be framed. No allocator success is assumed. -/
theorem tierCVecU64_append_grow_insert_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec value p oldData tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length = 8 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx20 : s0.readReg64 .x20 = value)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let stored := bytes ++ unpack64 value
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity capacity remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        tierCU64AppendStable s0 sf ∧ ∃ data : BitVec 64,
          (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
          MallocngCallAccounting 16 (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec p data newCapacity (capacity + 1) remaining ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (oldData, 8 * capacity, bytes))
        (tierCU64GrowRequest capacity) s0 sf⌝) := by
  dsimp only
  have hcall := tierCVecU64_append_grow_call_all_resources hAlloc γ h n sInit s0 vec oldData tp brkStart capacity bytes b ivs
    hfit hcount (by omega) hpc hrun hsp hx2 hcl
  dsimp only at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 516#64) hcl
  refine SepWP.weaken_pre (by unfold tierCU64AppendLocals; sep_entail)
    (heapVecU8_seq_frame (F := ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 8#64) ↦₆₄ p) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining)) hcall ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hdata, halign, hwrap, haccount, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = value := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = vec := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = s0.readReg64 .x0 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hn := tierCVecU64_grow_funding_resources h n capacity sInit hfit hcount
  have hsize : 8 * max (2 * capacity) 4 < 2^64 := by
    have hq := hn.2.2.2
    unfold MallocngMaxAllocSize at hq
    omega
  have hroom : capacity < max (2 * capacity) 4 := by omega
  have ht := tierCVecU64_append_after_grow_owned J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) s0 sm
    (s0.readReg64 .x0) vec value p data tp brkStart (max (2 * capacity) 4) capacity remaining bytes
    (tierCU64GrowBudget capacity bytes b) ivs hlen hroom hsize hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h22m h20m h21m h23m
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · rw [hspm]
    unfold tierCU64AppendLocals
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h8f, h22f, hstablef, hvmf, hR⟩, hframe⟩
    have hprocf : MallocngProcPreserved sm sf := by
      rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    have hstable : tierCU64AppendStable s0 sf := by
      unfold tierCU64AppendStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    have hwf : (MallocngInitBlock J γ).pureWf data
        (8 * max (2 * capacity) 4, bytes ++ unpack64 value) :=
      ⟨hdata, halign, hwrap, by simp only [List.length_append, unpack64_length]; omega⟩
    refine ⟨h8f, h22f, hstable, data, hwf, heapVecU8_callAccounting_resume haccount hprocf hvmf.2.1,
      Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    sep_entail

/-- Existing outcome follows by forgetting the exact entry-resource witness. -/
theorem tierCVecU64_append_grow_insert [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec value p oldData tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length = 8 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx20 : s0.readReg64 .x20 = value)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let stored := bytes ++ unpack64 value
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity capacity remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        tierCU64AppendStable s0 sf ∧ ∃ data : BitVec 64,
          (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
          MallocngCallAccounting 16 (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec p data newCapacity (capacity + 1) remaining ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (tierCU64GrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_grow_insert_resources hAlloc γ h n sInit s0 vec value p oldData tp brkStart capacity remaining bytes b ivs hfit hcount hlen hb hpc hrun hsp hx2 hx21 hx20 hx22 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
