module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthLinearMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete original nonempty length wrapper with a funded stock malloc body and final stock free. -/
theorem tierCVecU64_length_funded [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl)) (h : HeapContext)
    (s0 : State) (values : List (BitVec 64)) (input tp brkStart : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^63)
    (hpc : s0.pc = nestedPl17.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = input)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 values.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCRawResourcesFit h values.length s0) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let request := 8 * values.length
    let bfinal := mallocngFreeBudget false request (mallocngAllocBudget true request h.budget)
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 48#64) 48 ∗
        inputBytes input (u64Slice values) ∗ MallocngEnv mallocngIface h.γ A tp brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (listLengthU64 (values.map BitVec.toNat)) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes input (u64Slice values) ∗ memRegion (s0.sp - 48#64) 48 ∗
          MallocngPostEnv mallocngIface h.γ A tp brkStart bfinal h.dynamicIvs s0 sf ∗
          stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hpos := List.length_pos_iff.mpr hne
  have hb64 : 8 * values.length < 2^64 := by omega
  have hpay := u64PayloadLength_bound values
  have hpayload : u64PayloadLength values < 2^64 := by omega
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_enter s0 input values.length hpos hb hpc hrun hsp hx0 hx1 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = nestedPl17.base + 68#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (8 * values.length) ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length) ∧
        sm.readReg64 .x21 = input ∧ sm.readReg64 .x22 = BitVec.ofNat 64 values.length ∧
        tierCWordLengthEntryStable s0 sm) (tierCWordLengthSaved (s0.sp - 48#64) s0))
      (fun _ => ⌜False⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := inputBytes input (u64Slice values) ∗
      MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart h.budget h.dynamicIvs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, _, hlrm, h0m, h19m, h21m, h22m, hstablem⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfitsm : TierCRawResourcesFit h values.length sm := by
    simpa only [TierCRawResourcesFit, hvm.2.1, hvm.2.2.2.2.1] using hfit
  have htail := tierCVecU64_length_linear_malloc_return hAlloc h h.γ s0 sm values input tp brkStart
    hne hb64 hpayload hfitsm hpcm hrunm
    (by have hs := hsp
        simp only [State.spAligned, beq_iff_eq] at hs ⊢
        rw [hspm]
        bv_arith)
    h0m h19m h21m h22m hlrm hstablem hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface h.γ _ tp brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, hacc, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by simpa only [listLengthU64_model] using h0f,
      by rw [hspf, hspm]; bv_arith, hcsf, hproc,
      ?_⟩
    rw [heapVecU8_postEnv_prefix mallocngIface h.γ _ tp brkStart
      (mallocngFreeBudget false (8 * values.length)
        (mallocngAllocBudget true (8 * values.length) h.budget)) h.dynamicIvs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
