module

public import CaseStudies.AlloyRlp.Proofs.NestedChildDecodeSuccess
public import CaseStudies.AlloyRlp.Proofs.NestedVecChildCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual outer BL setup and complete real successful child decode through
its Rust return to +408. Child storage, exact run budget and the bounded cursor
are returned; any internal OOM contains the actual executed BL prefix. -/
theorem nestedVec_child_success_call [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed))
    (p tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcount : bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := nestedChildRunBudget 0 [] values b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 408#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
        ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (capacity = 0 → data = 1#64) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildOk (s0.sp + 48#64) data capacity values.length ∗
            ((s0.sp + 32#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
            ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - consumed)) ∗
            nestedChildGrowOld J γ data capacity (values.map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  have hc := nestedVec_child_call s0 hpc hrun hfp
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hc)
    (fun _ _ _ _ ht => ht))
    (F := inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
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
  have hg := nestedChild_decode_success hAlloc γ n hn hmax callState bytes values consumed ho
    p (s0.sp + 48#64) (s0.sp + 32#64) tp brkStart b ivs hcount hb hpcc hrunc
    (by simpa [callState, State.spAligned] using hsp)
    (by simp [callState]) (by simp [callState]) hclc
  dsimp only at hg
  have ha : s0.sp + 32#64 + 8#64 = s0.sp + 40#64 := by bv_arith
  simp only [callState, State.readReg64_writeReg64, State.readReg64_setPC] at hg
  have hg' : SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) _ _ _ _ _ :=
    MultiPlacedLib.sepWP_of_other_block (j := 10) (by decide) hclc hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg') ?_ ?_
  · rw [emp_sepConj]
    change _ ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 32#64 + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs callState ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes
    rw [ha, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState hprocc rfl]
    exact Entails.refl _
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, data, hzero, hQ⟩
    refine ⟨hspf, ?_, ?_, data, hzero, ?_⟩
    · simpa [CalleeSavedPreserved] using hcsf
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (nestedChildRunBudget 0 [] values b) ivs s0 callState sf rfl] at hQ
      simpa [ha] using hQ
  · intro sf Q hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨nestedChildLoopOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
