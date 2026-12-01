module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDecodedFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual cleanup of one decoded child, including zero capacity,
with its full grown allocation consumed and exact capacity-sized accounting. -/
theorem nestedVec_error_decoded_free_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (a : TierCAllocation) (record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : a.capacity < 2^64) (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 remaining)
    (hx21 : s0.readReg64 .x21 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 1 then 276#64 else 508#64)) s0
      (nestedDecodedChild J γ record values a ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = record + 32#64 ∧ nestedDecodeCleanupStable s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion record 24 ∗
          MallocngPostEnv J γ A tp brkStart (nestedDecodedNextFreeBudget a.capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  by_cases he : a.capacity = 0
  ·
    apply SepWP.weaken_pre (P' := ((record ↦₆₄ 0#64) ∗ ((record + 8#64) ↦₆₄ a.data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)) (by
      simp only [nestedDecodedChild, nestedChildGrowOld, he, ↓reduceIte, sepConj_emp]
      sep_entail)
    have hpure := SepWP.lift_noSyscalls
      (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedVec_error_child_free_empty s0 record remaining hpos hrem hpc hrun hx24 hx21)
    have hpure' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
          sf.readReg64 .x21 = record + 32#64 ∧ nestedDecodeCleanupStable s0 sf)
          (record ↦₆₄ 0#64)) :=
      SepWP.mono hpure (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpure'
      (F := ((record + 8#64) ↦₆₄ a.data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_
    · sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h21f, h22f, hstablef⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := hstablef.2.2.2.2.2.2.2.2.2.2.2
      have haccount : MallocngCallAccounting 0 0 s0 sf := by
        refine ⟨hproc, [], by simp, by simp, ?_⟩
        intro addr hm
        exact Or.inl (by simpa only [hvm.2.1] using hm)
      refine ⟨h21f, h22f, hstablef, haccount, Entails.trans hQ ?_⟩
      have henv : MallocngEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 ⊢ MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 sf := by
        unfold MallocngPostEnv
        apply Entails.sepExists_right ivs
        apply Entails.pure_right (heap_noOrphan_of_perm ivs hvm.2.1)
        have hproc : MallocngProcPreserved s0 sf := hstablef.2.2.2.2.2.2.2.2.2.2.2
        rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sf hproc hvm.2.2.1]
        exact Entails.refl _
      simp only [nestedDecodedNextFreeBudget, he, ↓reduceIte]
      apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left henv))))
      apply Entails.trans (Q := ((record ↦₆₄ 0#64) ∗ ((record + 8#64) ↦₆₄ a.data) ∗
          ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 sf ∗
        stackFrameAt s0.sp mallocngStackBytes) (by sep_entail)
        (sepConj_mono_left (nestedDecoded_record_forget record a.data 0 values.length))
  · simpa only [nestedDecodedNextFreeBudget, he, ↓reduceIte] using
      nestedVec_error_decoded_free_nonempty hAlloc γ s0 values a record tp brkStart remaining
        b ivs (by omega) hb hpos hrem hpc hrun hsp hx24 hx21 hcl

end CaseStudies.AlloyRlp.Proofs
