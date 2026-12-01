module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorPrefix
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGrowEntry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The whole first-allocation finish-grow routine, including the real
marker, malloc call, and saved-frame return. Its only allocator
premise is hAlloc; OOM remains the original exact allocator predicate. -/
theorem nestedOuter_finish_malloc_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hreq : 24 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * capacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (24 * capacity) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (24 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity)) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (24 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs none (24 * capacity) s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  have hpref := nestedOuter_finish_to_malloc_preserved s0 out capacity hpos hcap
    hpc hrun hsp hcl hx0 hx1 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC46.rebase nestedPl46.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = nestedPl46.base + 120#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (24 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        heapU64FinishStable s0 sm)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs none (24 * capacity) s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (24 * capacity)).toNat = 24 * capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block (j := 46) (by decide) hclm
  have hret := nestedOuter_malloc_finish_return_resources hAlloc γ s0 sm out
    (BitVec.ofNat 64 (24 * capacity)) tp brkStart b ivs (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h19m h20m hlrm hstablem hclm
  refine SepWP.mono (SepWP.weaken_pre ?_ hret) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true (24 * capacity) b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps hm.1, hm.2⟩

/-- Whole repeated-growth finish-grow routine. The old block is used exactly
once by realloc, with its initialized prefix retained on the new block and
the exact budget/no-orphan transition indexed by the original entry state. -/
theorem nestedOuter_finish_realloc_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hreq : 24 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take (24 * capacity)
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (24 * oldCapacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (24 * oldCapacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * capacity < 2^64 ∧ kept.length ≤ 24 * capacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (24 * capacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (24 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (MallocngInitBlock J γ).interp data (24 * capacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (24 * oldCapacity, oldBs)) (24 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf =>
        ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, 24 * oldCapacity, oldBs)) (24 * capacity + MaxAlignedAllocAlign) s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 30) hcl
  have hpref := nestedOuter_finish_to_realloc_preserved s0 out oldData oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hcl hx0 hx1 hx2 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC46.rebase nestedPl46.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = nestedPl46.base + 92#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 (24 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        heapU64FinishStable s0 sm)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, 24 * oldCapacity, oldBs)) (24 * capacity + MaxAlignedAllocAlign) s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngInitBlock J γ).pureWf oldData (24 * oldCapacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (24 * oldCapacity, oldBs) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (24 * capacity)).toNat = 24 * capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block (j := 46) (by decide) hclm
  have hret := nestedOuter_realloc_finish_return_resources hAlloc γ s0 sm out oldData
    (BitVec.ofNat 64 (24 * capacity)) tp brkStart (24 * oldCapacity) oldBs b ivs
    (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm
  refine SepWP.mono (SepWP.weaken_pre ?_ hret) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · simpa only [hbound] using hkept
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some (24 * oldCapacity, oldBs)) (24 * capacity) b)
          ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps hm.1, hm.2⟩

/-- Existing growth outcome, obtained by forgetting the stronger entry-resource trace. -/
theorem nestedOuter_finish_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hreq : 24 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * capacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (24 * capacity) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (24 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity)) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (24 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (24 * capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedOuter_finish_malloc_resources hAlloc γ s0 out tp brkStart capacity b ivs hpos hcap hreq hpc hrun hsp hx0 hx1 hx3 hx4 hx5 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

/-- Existing growth outcome, obtained by forgetting the stronger entry-resource trace. -/
theorem nestedOuter_finish_realloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hreq : 24 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take (24 * capacity)
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (24 * oldCapacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (24 * oldCapacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * capacity < 2^64 ∧ kept.length ≤ 24 * capacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (24 * capacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (24 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (MallocngInitBlock J γ).interp data (24 * capacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (24 * oldCapacity, oldBs)) (24 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf =>
        ⌜NestedOuterGrowthOom (24 * capacity + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedOuter_finish_realloc_resources hAlloc γ s0 out oldData tp brkStart oldCapacity capacity oldBs b ivs hold holdb hpos hcap hreq hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
