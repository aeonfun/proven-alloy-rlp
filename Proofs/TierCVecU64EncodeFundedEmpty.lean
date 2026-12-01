module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedEmptyMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete original empty encoder using the real funded stock malloc body. -/
theorem tierCVecU64_encode_empty_funded [RlpTierCHeapPlaced] (h : HeapContext)
    (s0 : State) (out tp brkStart : BitVec 64)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCFundingResourcesFit h (tierCWordEncodeFundingProfile 0) s0) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 144#64) 144 ∗
        MallocngEnv mallocngIface h.γ A tp brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ memRegion (s0.sp - 144#64) 144 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecU64Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [0xc0#8] ∗ mallocngIface.Block h.γ data 1 ∗
            MallocngPostEnv mallocngIface h.γ A tp brkStart (mallocngAllocBudget true 1 h.budget) h.dynamicIvs s0 sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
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
      (fun _ => ⌜False⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart h.budget h.dynamicIvs s0 ∗
      stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗ memRegion out 40) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, _, hlrm, h0m, h19m, _, h21m, h22m, _, h24m, hhighm⟩
  have hprocm : MallocngProcPreserved s0 sm := hhighm.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := tierCVecU64_encode_empty_funded_return h (tierCWordEncodeFundingProfile 0) s0 h.γ s0 sm out tp brkStart h.budget h.dynamicIvs
    hpcm hrunm (by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith)
    h0m h19m h21m h22m h24m hlrm hhighm.2.2.2.2.1 hclm hfit
    (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)])
    (heapRwCover_of_perm _ _ _ h.dynamicIvs (heapRwCover_refl _ _) (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hfit.2.2.1)
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface h.γ _ tp brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hdata, halign, hwrap, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc, data, hdata, halign, hwrap, ?_⟩
    rw [heapVecU8_postEnv_prefix mallocngIface h.γ _ tp brkStart (mallocngAllocBudget true 1 h.budget)
      h.dynamicIvs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
