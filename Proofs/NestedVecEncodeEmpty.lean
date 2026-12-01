module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyPrefix
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyMalloc
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedEncode_empty_prefix_scratch (sp : BitVec 64) :
    stackFrameAt sp 1296 = memRegion (sp - 272#64) 272 ∗
      stackFrameAt (sp - 272#64) mallocngStackBytes := by
  rw [show (1296 : Nat) = 272 + 1024 by decide, stackFrameAt_split sp 272 1024,
    stackFrameAt_eq_memRegion sp 272 (by decide),
    memRegion_split_sub sp 272 96 176]

theorem nestedEncode_empty_call_scratch (sp : BitVec 64) :
    memRegion (sp - 272#64) 96 ∗ stackFrameAt (sp - 272#64) mallocngStackBytes =
      stackFrameAt (sp - 176#64) mallocngStackBytes ∗ memRegion (sp - 1296#64) 96 := by
  have ha : sp - 176#64 - 96#64 = sp - 272#64 := by bv_arith
  have hb : sp - 176#64 - 1120#64 = sp - 1296#64 := by bv_arith
  simpa only [ha, hb] using nestedLength_helper_scratch (sp - 176#64)

/-- Complete empty nested encoder through the actual copy helper, one-byte
stock malloc, canonical c0, five result fields and RET. The single genuine
allocator OOM is retained internally; all1296 used scratch bytes are restored. -/
theorem nestedVec_encode_empty_allocated [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrameAt s0.sp 1296 ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ stackFrameAt s0.sp 1296 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [192#8] ∗ J.Block γ data 1 ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sf))
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 b.peakCount s0 sf⌝) := by
  dsimp only
  have hpref := nestedEncode_lift_pure
    (pure_nestedVec_encode_empty_prefix s0 out hpc hrun hsp hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _ _
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 b.peakCount s0 sf⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := stackFrameAt (s0.sp - 272#64) mallocngStackBytes ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      memRegion out 40) ?_ ?_
  · rw [nestedEncode_empty_prefix_scratch]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, hspm, hfpm, hlrm, h0m, h19m, h21m, h23m, h24m, h25m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have htail := nestedVec_encode_empty_malloc_return hAlloc γ s0 sm out 8#64 tp brkStart b ivs
      hpcm hrunm (by
        have hs := hsp
        simp only [State.spAligned, beq_iff_eq] at hs ⊢
        rw [hspm]
        bv_arith)
      (by rw [hfpm, hspm]; bv_arith) h0m h19m h21m h23m h24m h25m hlrm hvecm hclm
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
      (F := memRegion (s0.sp - 1296#64) 96))) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      apply Entails.trans (Q :=
        (memRegion (s0.sp - 272#64) 96 ∗ stackFrameAt (s0.sp - 272#64) mallocngStackBytes) ∗
          nestedEncodeCopiedSaved (s0.sp - 176#64) s0 8#64 0 ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
          memRegion out 40) (by sep_entail)
      rw [nestedEncode_empty_call_scratch]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨R, ⟨h0f, hspf, hcsf, hprocf, data, hdata, halign, hwrap, hR⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc,
        data, hdata, halign, hwrap, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart (mallocngAllocBudget true 1 b)
        ivs s0 sm sf hvm.2.1, hspm] at hR
      apply Entails.trans (sepConj_mono_left hR)
      rw [nestedEncode_empty_prefix_scratch, memRegion_split_sub s0.sp 272 96 176]
      apply Entails.trans (Q :=
        (stackFrameAt (s0.sp - 176#64) mallocngStackBytes ∗ memRegion (s0.sp - 1296#64) 96) ∗
          memRegion (s0.sp - 176#64) 176 ∗
          pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
          pointsToBytes data [192#8] ∗ J.Block γ data 1 ∗
          MallocngPostEnv J γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
            (mallocngAllocBudget true 1 b) ivs s0 sf) (by sep_entail)
      rw [← nestedEncode_empty_call_scratch]
      sep_entail
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨(heapVecU8_oom_prefix hprocm hvm.2.1).mp ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
