module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeCopiedFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every copied child is released by the actual cleanup code. Empty children
skip free and keep the budget; nonempty children consume exactly their owned
allocation. The initialized descriptor remains available for outer free. -/
theorem nestedVec_encode_copied_free_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (record data tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : values.length < 2^64) (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1160#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 remaining)
    (hx19 : s0.readReg64 .x19 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if remaining = 1 then 1180#64 else 1160#64)) s0
      (nestedInputCopiedChild J γ record data values ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x23 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x19 = record + 32#64 ∧ nestedEncodeFreedStable s0 sf ∧
        (Q ⊢ memRegion record 24 ∗
          MallocngPostEnv J γ A tp brkStart (nestedInputNextFreeBudget values b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  by_cases he : values = []
  · subst values
    apply SepWP.weaken_pre (P' := ⌜data = 1#64⌝ ∗
      ((record ↦₆₄ 0#64) ∗ ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ 0#64) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)) (by
      simp only [nestedInputCopiedChild, List.length_nil, ↓reduceIte]
      sep_entail)
    apply SepWP.pure_elim
    intro hdata
    have hpure := SepWP.lift_noSyscalls
      (prog := nestedPC15.rebase nestedPl15.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedVec_encode_child_free_empty s0 record remaining hpos hrem hpc hrun hx23 hx19)
    have hpure' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x23 = BitVec.ofNat 64 (remaining - 1) ∧
          sf.readReg64 .x19 = record + 32#64 ∧ nestedEncodeFreedStable s0 sf)
          (record ↦₆₄ 0#64)) :=
      SepWP.mono hpure (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpure'
      (F := ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ 0#64) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_
    · sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h21f, h22f, hstablef⟩, hQ⟩
      refine ⟨h21f, h22f, hstablef, Entails.trans hQ ?_⟩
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
      simp only [nestedInputNextFreeBudget, ↓reduceIte]
      apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left henv))))
      apply Entails.trans (Q := ((record ↦₆₄ 0#64) ∗ ((record + 8#64) ↦₆₄ data) ∗
          ((record + 16#64) ↦₆₄ 0#64)) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 sf ∗
        stackFrameAt s0.sp mallocngStackBytes) (by sep_entail)
        (sepConj_mono_left (nestedCopied_record_forget record data 0))
  · simpa only [nestedInputNextFreeBudget, he, ↓reduceIte] using
      nestedVec_encode_copied_free_nonempty hAlloc γ s0 values record data tp brkStart remaining
        b ivs he hb hpos hrem hpc hrun hsp hx23 hx19 hcl

end CaseStudies.AlloyRlp.Proofs
