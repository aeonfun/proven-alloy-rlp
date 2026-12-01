module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOuterFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual outer-capacity load and free request, real stock free with
exact descriptor-array ownership, and complete encoder ABI/RET. -/
theorem nestedVec_encode_copied_outer_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data tp brkStart : BitVec 64) (length : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < length) (hlen : length < 2^64)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * length)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 1180#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data)
    (hx22 : s0.readReg64 .x22 = 0#64) (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗ nestedEncodeSaveSlots s0.sp entry ∗
        memRegion data (24 * length) ∗ J.Block γ data (24 * length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (s0.sp + 80#64) 96 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false (24 * length) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := nestedEncode_lift_pure
    (pure_nestedVec_encode_outer_free_request s0 data length hpos hlen hpc hrun hsp hx20)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref
    (F := nestedEncodeSaveSlots s0.sp entry ∗ memRegion data (24 * length) ∗
      J.Block γ data (24 * length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hlrm, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm : sm.sp = s0.sp := hstablem.1
  have hprocm : MallocngProcPreserved s0 sm := by
    unfold nestedEncodeCleanupStable nestedEncodeCleanupHighStable at hstablem
    exact hstablem.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h22m : sm.readReg64 .x22 = 0#64 := by
    unfold nestedEncodeCleanupStable nestedEncodeCleanupHighStable at hstablem
    simp_all
  have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold nestedEncodeCleanupStable nestedEncodeCleanupHighStable at hstablem
    simp_all
  have htail := nestedVec_encode_outer_free_return hAlloc γ entry sm data tp brkStart (24 * length)
    b ivs hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h0m h22m hlrm hvecm hclm
  dsimp only at htail
  have hn : (data == 0#64) = false := by simpa using hdata
  rw [hn] at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := (s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length))) ?_
  · rw [hspm]
    simp only [MallocngFreeableBlock, hdata, ↓reduceIte]
    rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, _, hR'⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, Entails.trans hR ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (24 * length) b) ivs s0 sm sf hvm.2.1, hspm] at hR'
    apply Entails.trans (sepConj_mono_left hR')
    sep_entail

end CaseStudies.AlloyRlp.Proofs
