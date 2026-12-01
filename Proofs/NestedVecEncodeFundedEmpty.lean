module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyPrefix
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFundedEmptyMalloc
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmpty
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete original empty nested encoder with actual funded stock malloc. -/
theorem nestedVec_encode_empty_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrameAt s0.sp 1296 ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ stackFrameAt s0.sp 1296 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [192#8] ∗ mallocngIface.Block γ data 1 ∗
            MallocngPostEnv mallocngIface γ A tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sf))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hpref := nestedEncode_lift_pure
    (pure_nestedVec_encode_empty_prefix s0 out hpc hrun hsp hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _ _
      (fun _ => ⌜False⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := stackFrameAt (s0.sp - 272#64) mallocngStackBytes ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      memRegion out 40) ?_ ?_
  · rw [nestedEncode_empty_prefix_scratch]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, hspm, hfpm, hlrm, h0m, h19m, h21m, h23m, h24m, h25m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have htail := nestedVec_encode_empty_funded_malloc_return h n sInit γ s0 sm out 8#64 tp brkStart b ivs
      hpcm hrunm (by
        have hs := hsp
        simp only [State.spAligned, beq_iff_eq] at hs ⊢
        rw [hspm]
        bv_arith)
      (by rw [hfpm, hspm]; bv_arith) h0m h19m h21m h23m h24m h25m hlrm hvecm hclm hf hcost hcount
      (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
      (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
      (by simpa only [hvm.2.1] using hmapped)
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
      (F := memRegion (s0.sp - 1296#64) 96))) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      apply Entails.trans (Q :=
        (memRegion (s0.sp - 272#64) 96 ∗ stackFrameAt (s0.sp - 272#64) mallocngStackBytes) ∗
          nestedEncodeCopiedSaved (s0.sp - 176#64) s0 8#64 0 ∗
          MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
          memRegion out 40) (by sep_entail)
      rw [nestedEncode_empty_call_scratch]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨R, ⟨h0f, hspf, hcsf, hprocf, data, hdata, halign, hwrap, hR⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc,
        data, hdata, halign, hwrap, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix mallocngIface γ _ tp brkStart (mallocngAllocBudget true 1 b)
        ivs s0 sm sf hvm.2.1, hspm] at hR
      apply Entails.trans (sepConj_mono_left hR)
      rw [nestedEncode_empty_prefix_scratch, memRegion_split_sub s0.sp 272 96 176]
      apply Entails.trans (Q :=
        (stackFrameAt (s0.sp - 176#64) mallocngStackBytes ∗ memRegion (s0.sp - 1296#64) 96) ∗
          memRegion (s0.sp - 176#64) 176 ∗
          pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
          pointsToBytes data [192#8] ∗ mallocngIface.Block γ data 1 ∗
          MallocngPostEnv mallocngIface γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
            (mallocngAllocBudget true 1 b) ivs s0 sf) (by sep_entail)
      rw [← nestedEncode_empty_call_scratch]
      sep_entail
    · intro sf R hs ho
      exact ho

end CaseStudies.AlloyRlp.Proofs
