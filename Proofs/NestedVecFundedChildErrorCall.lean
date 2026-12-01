module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedDecodeError
public import CaseStudies.AlloyRlp.Proofs.NestedVecChildCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual outer BL setup, every reviewed child decoding error, real child
cleanup and Rust return to +408, retaining the exact released budget and all
scratch. All child growth calls are directly funded from reviewed resources. -/
theorem nestedVec_child_error_call_funded [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (global : HeapContext) (n : Nat) (sInit : State)
    (s0 : State) (bytes : List UInt8) (e : DecodeError) (he : decodeVecU8 bytes = .error e)
    (p : BitVec 64) (hcount : bytes.length ≤ n)
    (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hResources : TierCNestedDecodeResourcesFit global n sInit)
    (hbaseCount : heapPeakCount h ≤ tierCPeakCount global n)
    (hbaseCost : heapPeakCost h bytes.length ≤ tierCPeakCost global n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem h.dynamicIvs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (global.staticIvs ++ h.dynamicIvs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 408#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
        ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (budget : MallocngBudget) (index : Nat), HeapBudgetPost { h with iface := mallocngIface } bytes.length 0 budget ∧
          index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildErr (s0.sp + 48#64) (BitVec.ofNat 64 index) ∗ memRegion (s0.sp + 32#64) 16 ∗
            MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      := by
  dsimp only
  have hc := nestedVec_child_call s0 hpc hrun hfp
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hc)
    (fun _ _ _ _ ht => ht))
    (F := inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst hc
  apply SepWP.done hpcc hrunc
  intro hclc
  let callState := (((s0.writeReg64 .x0 (s0.sp + 48#64)).writeReg64 .x1
    (s0.sp + 32#64)).writeReg64 .lr (nestedPl13.base + 408#64)).setPC nestedChildPl10.base
  have hprocc : MallocngProcPreserved s0 callState := by simp [callState, MallocngProcPreserved]
  have hg := nestedChild_decode_error_funded h hAlloc global n sInit callState bytes e he
    p (s0.sp + 48#64) (s0.sp + 32#64) hcount hb hfit hpcc hrunc
    (by simpa [callState, State.spAligned] using hsp)
    (by simp [callState]) (by simp [callState]) hclc hResources hbaseCount hbaseCost hconserve hcover hmapped
  dsimp only at hg
  have ha : s0.sp + 32#64 + 8#64 = s0.sp + 40#64 := by bv_arith
  simp only [callState, State.readReg64_writeReg64, State.readReg64_setPC] at hg
  have hg' : SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) _ _ _ _ _ :=
    MultiPlacedLib.sepWP_of_other_block (j := 10) (by decide) hclc hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg') ?_
  · rw [emp_sepConj]
    change _ ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 32#64 + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs callState ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes
    rw [ha, ← heapVecU8_env_prefix mallocngIface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 callState hprocc rfl]
    exact Entails.refl _
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, budget, index, hbudget, hi, hcode, hQ⟩
    refine ⟨hspf, ?_, ?_, budget, index, hbudget, hi, hcode, ?_⟩
    · simpa [CalleeSavedPreserved] using hcsf
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [heapVecU8_postEnv_prefix mallocngIface h.γ _ h.tp h.brkStart
        budget h.dynamicIvs s0 callState sf rfl] at hQ
      simpa [ha] using hQ

end CaseStudies.AlloyRlp.Proofs
