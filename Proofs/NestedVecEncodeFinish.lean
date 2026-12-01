module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeCopiedCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual success-result stores followed by all temporary child/outer frees,
full saved-frame restoration and RET. The canonical output block and bytes
may stay in the separating frame; only temporary copies are consumed. -/
theorem nestedVec_encode_finish_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out data copy tp brkStart : BitVec 64) (size : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children, child.1.length < 2^64) (hsize : size < 2^63)
    (hwf : (MallocngFreeableBlock J γ).pureWf copy (24 * children.length)) (hcopy : copy ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 1068#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 size)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) b)
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((memRegion out 40 ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 56#64) ↦₆₄ data)) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ nestedEncodeSaveSlots s0.sp entry ∗
        nestedInputCopied J γ copy children ∗ J.Block γ copy (24 * children.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          memRegion (s0.sp + 80#64) 96 ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpos := List.length_pos_iff.mpr hne
  have hresult := nestedEncode_lift_pure
    (pure_nestedVec_encode_result s0 out data copy children.length size (by omega) hsize
      hpc hrun hsp hfp hx21 hx23)
  simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hresult
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 1160#64) hcl
  refine SepWP.bind_sepPost hresult
    (F := ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ nestedEncodeSaveSlots s0.sp entry ∗
      nestedInputCopied J γ copy children ∗ J.Block γ copy (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h20m, h22m, _, hc, hstablem⟩
  have h19m := hc (by omega)
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm : sm.sp = s0.sp := hstablem.1
  have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold nestedEncodeWriteStable at hstablem
    simp_all
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2
  have htail := nestedVec_encode_copied_cleanup_return hAlloc γ entry sm children copy tp brkStart b ivs
    hne hb hchildren hwf hcopy hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    h20m h22m (hstablem.2.2.1.trans hx23) h19m hvecm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
      ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
      ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 56#64) ↦₆₄ data)))) ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, hR'⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, Entails.trans hR ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (24 * children.length)
        (nestedInputFreeBudget (children.map Prod.fst) b)) ivs s0 sm sf hvm.2.1, hspm] at hR'
    apply Entails.trans (sepConj_mono_left hR')
    sep_entail

end CaseStudies.AlloyRlp.Proofs
