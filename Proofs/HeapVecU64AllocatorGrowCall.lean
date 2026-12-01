module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowPush
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The decoder's actual first grow-one call, from +656 to +664. The input
and the other loop locals are returned unchanged, together with the real new
RawVec, allocator ownership, both growth frames and the entire allocator stack. -/
theorem heapVecU64_growCall_malloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (cursor oldData p tp brkStart : BitVec 64) (length remaining : Nat)
    (rest : List UInt8) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 664#64) s0
      (heapU64LoopLocals s0.sp cursor oldData 0 length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = heapPl11.base + 664#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 32 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 32 b.peakCount) s0 sf ∧
          (Q ⊢
            heapU64LoopLocals s0.sp cursor data 4 length remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (J.Block γ data 32 ∗ memRegion data 32) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 32 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart 32 b ivs s0 sf⌝) := by
  dsimp only
  have hsetup := heapVecU64_grow_call s0 hpc hrun
  have hsp0 := heapU8CallSetup_sp s0 (heapPl11.base + 664#64) heapPl7.base s0.sp
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl7.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hsetup)
    (fun _ _ _ _ hp => hp))
    (F := heapU64LoopLocals s0.sp cursor oldData 0 length remaining ∗
      pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst hc
  apply SepWP.done hpcc hrunc
  intro hclc
  let callState := (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
    (heapPl11.base + 664#64)).setPC heapPl7.base)
  have hspc : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
      (heapPl11.base + 664#64)).setPC heapPl7.base).spAligned = true := by
    rw [hsp0.2.1]
    exact hsp
  have hprocc : MallocngProcPreserved s0
      (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl11.base + 664#64)).setPC heapPl7.base) := by
    simp [MallocngProcPreserved]
  apply MultiPlacedLib.sepWP_of_other_block (j := 7) (by decide) hclc
  have hg := heapVecU64_grow_malloc hAlloc γ _ s0.sp oldData tp brkStart b ivs
    hpcc hrunc hspc hsp0.2.2 hclc
  dsimp only at hg
  rw [hsp0.1, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState
    hprocc rfl] at hg
  simp only [State.readReg64_writeReg64, State.readReg64_setPC] at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := heapU8GrowResidue s0.sp cursor length remaining p rest)
    (SepWP.mono hg (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [emp_sepConj]
    unfold heapU64LoopLocals heapU8GrowResidue
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapU8GrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps (heapOom_noOrphan_of_perm _ rfl) ho.1, ho.2⟩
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
        (mallocngAllocBudget true 32 b) ivs s0 callState sf rfl] at hQ
      apply Entails.trans (sepConj_mono_left hQ)
      unfold heapU64LoopLocals heapU8GrowResidue
      sep_entail

/-- The repeated-growth call at the same decoder instructions, including the
actual realloc, both frame restorations and exact initialized-prefix ownership.
No allocator LR-preservation or unchanged-state-on-OOM premise is used. -/
theorem heapVecU64_growCall_realloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (cursor oldData p tp brkStart : BitVec 64)
    (capacity length remaining : Nat) (oldBs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let newCapacity := max (2 * capacity) 4
    let kept := oldBs.take (8 * newCapacity)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 664#64) s0
      (heapU64LoopLocals s0.sp cursor oldData capacity length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (8 * capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (8 * capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = heapPl11.base + 664#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 8 * newCapacity < 2^64 ∧ kept.length ≤ 8 * newCapacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (8 * newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            heapU64LoopLocals s0.sp cursor data newCapacity length remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * newCapacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (8 * newCapacity + MaxAlignedAllocAlign) b ivs s0 sf⌝) := by
  dsimp only
  have hsetup := heapVecU64_grow_call s0 hpc hrun
  have hsp0 := heapU8CallSetup_sp s0 (heapPl11.base + 664#64) heapPl7.base s0.sp
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl7.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hsetup)
    (fun _ _ _ _ hp => hp))
    (F := heapU64LoopLocals s0.sp cursor oldData capacity length remaining ∗
      pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      ⌜(MallocngInitBlock J γ).pureWf oldData (8 * capacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (8 * capacity, oldBs) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst hc
  apply SepWP.done hpcc hrunc
  intro hclc
  let callState := (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
    (heapPl11.base + 664#64)).setPC heapPl7.base)
  have hspc : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
      (heapPl11.base + 664#64)).setPC heapPl7.base).spAligned = true := by
    rw [hsp0.2.1]
    exact hsp
  have hprocc : MallocngProcPreserved s0
      (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl11.base + 664#64)).setPC heapPl7.base) := by
    simp [MallocngProcPreserved]
  apply MultiPlacedLib.sepWP_of_other_block (j := 7) (by decide) hclc
  have hg := heapVecU64_grow_realloc hAlloc γ _ s0.sp oldData tp brkStart capacity oldBs b ivs
    hpos hcap hreq hpcc hrunc hspc hsp0.2.2 hclc
  dsimp only at hg
  rw [hsp0.1, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState hprocc rfl] at hg
  simp only [State.readReg64_writeReg64, State.readReg64_setPC] at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := heapU8GrowResidue s0.sp cursor length remaining p rest)
    (SepWP.mono hg (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [emp_sepConj]
    unfold heapU64LoopLocals heapU8GrowResidue
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapU8GrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps (heapOom_noOrphan_of_perm _ rfl) ho.1, ho.2⟩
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
        (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b)
        ivs s0 callState sf rfl] at hQ
      apply Entails.trans (sepConj_mono_left hQ)
      unfold heapU64LoopLocals heapU8GrowResidue
      sep_entail

end CaseStudies.AlloyRlp.Proofs
