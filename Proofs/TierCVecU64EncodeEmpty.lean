module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeEmptyMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual empty Vec<u64> encoder, with its real one-byte output
allocation, canonical payload, transferred token, result record and ABI/RET.
The stock allocator's precise OOM alternative still needs exclusion for the
reviewed Tier C total-return target. -/
theorem tierCVecU64_encode_empty_allocated [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 144#64) 144 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ memRegion (s0.sp - 144#64) 144 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecU64Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [0xc0#8] ∗ J.Block γ data 1 ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 b.peakCount s0 sf⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_empty_enter s0 out hpc hrun hsp hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 144#64 ∧ sm.readReg64 .fp = s0.sp - 96#64 ∧
        sm.readReg64 .lr = nestedPl14.base + 240#64 ∧ sm.readReg64 .x0 = 1#64 ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = 8#64 ∧ sm.readReg64 .x21 = 0#64 ∧
        sm.readReg64 .x22 = 1#64 ∧ sm.readReg64 .x23 = 8#64 ∧ sm.readReg64 .x24 = 0#64 ∧
        wordEncodeHighStable s0 sm) (wordEncodeSaved (s0.sp - 144#64) s0))
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 b.peakCount s0 sf⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ (mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗ memRegion out 40) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, _, hlrm, h0m, h19m, _, h21m, h22m, _, h24m, hhighm⟩
  have hprocm : MallocngProcPreserved s0 sm := hhighm.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := tierCVecU64_encode_empty_malloc_return hAlloc γ s0 sm out tp brkStart b ivs
    hpcm hrunm (by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith)
    h0m h19m h21m h22m h24m hlrm hhighm.2.2.2.2.1 hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hdata, halign, hwrap, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc, data, hdata, halign, hwrap, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart (mallocngAllocBudget true 1 b)
      ivs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨(heapVecU8_oom_prefix hprocm hvm.2.1).mp ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
