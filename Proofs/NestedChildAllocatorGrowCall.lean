module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose
public import CaseStudies.AlloyRlp.Proofs.NestedByteAllocatorGrow
public import CaseStudies.AlloyRlp.Proofs.NestedChildItemGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The decoder's actual first grow-one call, from +340 to +348. The input
and the other loop locals are returned unchanged, together with the real new
RawVec, allocator ownership, both growth frames and the entire allocator stack. -/
theorem nestedChild_growCall_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (cursor oldData p tp brkStart : BitVec 64) (length remaining : Nat)
    (rest : List UInt8) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 372#64) s0
      (heapU8LoopLocals s0.sp cursor oldData 0 length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedChildPl10.base + 372#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 8 b.peakCount) s0 sf ∧
          (Q ⊢
            heapU8LoopLocals s0.sp cursor data 8 length remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (J.Block γ data 8 ∗ memRegion data 8) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 8 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom 8 b.peakCount s0 sf⌝) := by
  dsimp only
  have hsetup := nestedChild_grow_call s0 hpc hrun
  have hsp0 := heapU8CallSetup_sp s0 (nestedChildPl10.base + 372#64) nestedBytePl41.base s0.sp
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hsetup)
    (fun _ _ _ _ hp => hp))
    (F := heapU8LoopLocals s0.sp cursor oldData 0 length remaining ∗
      pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst hc
  apply SepWP.done hpcc hrunc
  intro hclc
  let callState := (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
    (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base)
  have hspc : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
      (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base).spAligned = true := by
    rw [hsp0.2.1]
    exact hsp
  have hprocc : MallocngProcPreserved s0
      (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base) := by
    simp [MallocngProcPreserved]
  apply MultiPlacedLib.sepWP_of_other_block (j := 41) (by decide) hclc
  have hg := nestedByte_grow_malloc hAlloc γ _ s0.sp oldData tp brkStart b ivs
    hpcc hrunc hspc hsp0.2.2 hclc
  dsimp only at hg
  rw [hsp0.1, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState
    hprocc rfl] at hg
  simp only [State.readReg64_writeReg64, State.readReg64_setPC] at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := heapU8GrowResidue s0.sp cursor length remaining p rest)
    (SepWP.mono hg (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [emp_sepConj]
    unfold heapU8LoopLocals heapU8GrowResidue
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedOuterGrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hg
    rcases hg with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, ?_, ?_, ?_, data, hne, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocc rfl haccount, ?_⟩
    · simpa [CalleeSavedPreserved] using hcsf
    · simpa using hlrf
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngAllocBudget true 8 b) ivs s0 callState sf rfl] at hQ
      apply Entails.trans (sepConj_mono_left hQ)
      unfold heapU8LoopLocals heapU8GrowResidue
      sep_entail

/-- The repeated-growth call at the same decoder instructions, including the
actual realloc, both frame restorations and exact initialized-prefix ownership.
No allocator LR-preservation or unchanged-state-on-OOM premise is used. -/
theorem nestedChild_growCall_realloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (cursor oldData p tp brkStart : BitVec 64)
    (capacity length remaining : Nat) (oldBs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    let kept := oldBs.take newCapacity
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 372#64) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedChildPl10.base + 372#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + newCapacity < 2^64 ∧ kept.length ≤ newCapacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            heapU8LoopLocals s0.sp cursor data newCapacity length remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (newCapacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) newCapacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom
        (newCapacity + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  have hsetup := nestedChild_grow_call s0 hpc hrun
  have hsp0 := heapU8CallSetup_sp s0 (nestedChildPl10.base + 372#64) nestedBytePl41.base s0.sp
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hsetup)
    (fun _ _ _ _ hp => hp))
    (F := heapU8LoopLocals s0.sp cursor oldData capacity length remaining ∗
      pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst hc
  apply SepWP.done hpcc hrunc
  intro hclc
  let callState := (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
    (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base)
  have hspc : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
      (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base).spAligned = true := by
    rw [hsp0.2.1]
    exact hsp
  have hprocc : MallocngProcPreserved s0
      (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base) := by
    simp [MallocngProcPreserved]
  apply MultiPlacedLib.sepWP_of_other_block (j := 41) (by decide) hclc
  have hg := nestedByte_grow_realloc hAlloc γ _ s0.sp oldData tp brkStart capacity oldBs b ivs
    hpos hcap hreq hpcc hrunc hspc hsp0.2.2 hclc
  dsimp only at hg
  rw [hsp0.1, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState hprocc rfl] at hg
  simp only [State.readReg64_writeReg64, State.readReg64_setPC] at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := heapU8GrowResidue s0.sp cursor length remaining p rest)
    (SepWP.mono hg (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [emp_sepConj]
    unfold heapU8LoopLocals heapU8GrowResidue
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedOuterGrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hg
    rcases hg with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, ?_, ?_, ?_, data, hne, halign, hwrap, hkept,
      heapVecU8_callAccounting_prefix hprocc rfl haccount, ?_⟩
    · simpa [CalleeSavedPreserved] using hcsf
    · simpa using hlrf
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b)
        ivs s0 callState sf rfl] at hQ
      apply Entails.trans (sepConj_mono_left hQ)
      unfold heapU8LoopLocals heapU8GrowResidue
      sep_entail

end CaseStudies.AlloyRlp.Proofs
