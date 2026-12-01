module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDecodedStep
public import VerifiedLibraries.Mallocng.Proofs.Internal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real repeated decoded-child error cleanup loop. Every owned child is consumed exactly
once, including arbitrary mixtures of empty and nonempty children, and the
entire descriptor array remains writable for the final stock outer free. -/
theorem nestedVec_error_decoded_free_loop [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × TierCAllocation))
    (record tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx21 : s0.readReg64 .x21 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 276#64) s0
      (nestedDecodedChildren J γ record children ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = 0#64 ∧
        sf.readReg64 .x21 = record + 8#64 + BitVec.ofNat 64 (24 * children.length) ∧
        nestedDecodeCleanupStable s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion record (24 * children.length) ∗
          MallocngPostEnv J γ A tp brkStart (nestedDecodedFreeBudget children b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  induction children generalizing s0 record b ivs with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    have hs := nestedVec_error_decoded_free_step hAlloc γ s0 values a record tp brkStart
      ((values, a) :: rest).length b ivs (hchildren (values, a) (by simp))
      (by simp) (by omega) hpc hrun hsp hx24 hx21 hcl
    dsimp only at hs
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl13.base + (if ((values, a) :: rest).length = 1 then 276#64 else 508#64)) hcl
    refine SepWP.weaken_pre (by simp only [nestedDecodedChildren]; sep_entail)
      (heapVecU8_seq_frame (F := nestedDecodedChildren J γ (record + 24#64) rest) hs ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨h21m, h22m, hstablem, haccountm, hQ⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases ht : rest = []
    · subst rest
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte] at hpcm
      apply SepWP.done hpcm hrunm
      refine ⟨by simpa using h21m, ?_, hstablem, ?_, ?_⟩
      · rw [h22m]; simp only [List.length_cons, List.length_nil]; bv_arith
      · exact haccountm
      · apply Entails.trans (sepConj_mono_left hQ)
        simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mul_one,
          nestedDecodedFreeBudget, nestedDecodedChildren, sepConj_emp]
          using (Entails.refl (memRegion record 24 ∗
            MallocngPostEnv J γ (mallocngAddrsOfPlacement
              (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
              (nestedDecodedNextFreeBudget a.capacity b) ivs s0 sm ∗ stackFrameAt s0.sp mallocngStackBytes))
    · have hrest := List.length_pos_iff.mpr ht
      have hnot : ((values, a) :: rest).length ≠ 1 := by simp only [List.length_cons]; omega
      simp only [hnot, ↓reduceIte] at hpcm
      have hpre : Q ∗ nestedDecodedChildren J γ (record + 24#64) rest ⊢
          ∃∗ ivsm : List (BitVec 64 × Nat),
            ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
            ((nestedDecodedChildren J γ (record + 24#64) rest ∗
              MallocngEnv J γ (mallocngAddrsOfPlacement
                (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
                (nestedDecodedNextFreeBudget a.capacity b) ivsm sm ∗ stackFrameAt sm.sp mallocngStackBytes) ∗
              memRegion record 24) := by
        apply Entails.trans (sepConj_mono_left hQ)
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        apply Entails.sepExists_mono
        intro ivsm
        rw [hstablem.1]
        sep_entail
      apply SepWP.weaken_pre hpre
      apply SepWP.exists_elim
      intro ivsm
      apply SepWP.pure_elim
      intro hno
      have hloop := ih sm (record + 24#64) (nestedDecodedNextFreeBudget a.capacity b) ivsm ht
        (by simp only [List.length_cons] at hb; omega)
        (fun child hc => hchildren child (List.mem_cons_of_mem _ hc)) hpcm hrunm
        (by simpa only [State.spAligned, hstablem.1] using hsp)
        (by simpa only [List.length_cons, Nat.add_sub_cancel] using h21m)
        (by rw [h22m]; bv_arith) hclm
      refine SepWP.mono (heapVecU8_frame hloop (F := memRegion record 24)) ?_
      intro sf R hpcf hrunf hf
      rcases hf with ⟨R', ⟨h21f, h22f, hstablef, haccountf, hR'⟩, hR⟩
      refine ⟨h21f, ?_, nestedDecodeCleanupStable_trans hstablem hstablef, ?_, Entails.trans hR ?_⟩
      · rw [h22f]; simp only [List.length_cons]; bv_arith
      · refine ⟨(nestedDecodeCleanupStable_trans hstablem hstablef).2.2.2.2.2.2.2.2.2.2.2, ?_⟩
        simpa using VerifiedLibraries.Mallocng.Proofs.MallocngMappedDelta.trans haccountm.2 haccountf.2
      · apply Entails.trans (sepConj_mono_left hR')
        have henv := heapVecU8_postEnv_trans J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (nestedDecodedFreeBudget rest (nestedDecodedNextFreeBudget a.capacity b))
          ivs ivsm s0 sm sf hno
        apply Entails.trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left henv)))
        have hsize : 24 * ((values, a) :: rest).length = 24 + 24 * rest.length := by simp; omega
        simp only [nestedDecodedFreeBudget]
        rw [hstablem.1, hsize, memRegion_split record 24 (24 * rest.length) (by omega)]
        sep_entail

end CaseStudies.AlloyRlp.Proofs
