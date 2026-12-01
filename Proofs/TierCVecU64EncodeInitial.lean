module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete nonempty encoder initialization from the real function entry
through copy malloc, all memcpy instructions and exact sizing to the second
stock malloc. The original borrowed slice, pending HeapOut and saved frame
remain owned. No successful allocator outcome is assumed. -/
theorem tierCVecU64_encode_initial [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List (BitVec 64)) (input out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^63)
    (hmax : 8 * values.length ≤ MallocngMaxAllocSize)
    (hencoded : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = input)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 values.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 144#64) 144 ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
        inputBytes input (u64Slice values) ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 size ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 size ∧ sf.readReg64 .lr = nestedPl14.base + 240#64 ∧
        sf.sp = s0.sp - 144#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable s0 sf ∧
        MallocngCallAccounting 16 (MallocngStepBound (8 * values.length) b.peakCount) s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x20 = data ∧
          sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * values.length < 2^64 ∧
          (Q ⊢ J.Block γ data (8 * values.length) ∗
            pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗ inputBytes input (u64Slice values) ∗
            wordEncodeSaved (s0.sp - 144#64) s0 ∗ memRegion out 40 ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (8 * values.length) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard (8 * values.length) b.peakCount s0 sf⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_enter s0 input out values.length (List.length_pos_iff.mpr hne)
      hb hpc hrun hsp hx0 hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 144#64 ∧ sm.readReg64 .fp = s0.sp - 96#64 ∧
        sm.readReg64 .lr = nestedPl14.base + 88#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x19 = out ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x23 = input ∧
        wordEncodeHighStable s0 sm) (wordEncodeSaved (s0.sp - 144#64) s0))
      (fun sf => ⌜MallocngOomCond Syscall.standard (8 * values.length) b.peakCount s0 sf⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ (mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
      inputBytes input (u64Slice values) ∗ memRegion out 40) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, hfpm, hlrm, h0m, h19m, h21m, h22m, h23m, hhighm⟩
  have hprocm : MallocngProcPreserved s0 sm := hhighm.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := tierCVecU64_encode_copy_malloc hAlloc γ s0 sm values input out tp brkStart b ivs
    hne (by omega) hmax hencoded hpcm hrunm (by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith)
    h0m h19m h21m h22m h23m hlrm hhighm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, h22f, hlrf, hspf, hfpf, h19f, h21f, h24f, hhighf, haccount,
      data, h20f, h23f, hdata, halign, hwrap, hQ⟩
    refine ⟨h0f, h22f, hlrf, hspf.trans hspm, hfpf.trans hfpm, h19f, h21f, h24f, hhighf,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount,
      data, h20f, h23f, hdata, halign, hwrap, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart (mallocngAllocBudget true (8 * values.length) b)
      ivs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨(heapVecU8_oom_prefix hprocm hvm.2.1).mp ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
