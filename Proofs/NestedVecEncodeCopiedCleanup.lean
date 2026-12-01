module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeCopiedOuterFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual encoder cleanup: every copied child free, the outer
free, all 176-byte saved-frame loads and RET. Exact budget and no-orphan
composition consume precisely the temporary copies. Output stays framed. -/
theorem nestedVec_encode_copied_cleanup_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (data tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children, child.1.length < 2^64)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * children.length)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 1160#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hx19 : s0.readReg64 .x19 = data + 8#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) b)
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedInputCopied J γ data children ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        (((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ nestedEncodeSaveSlots s0.sp entry) ∗
        J.Block γ data (24 * children.length))
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
          memRegion (s0.sp + 80#64) 96 ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hloop := nestedVec_encode_copied_free_loop hAlloc γ s0 children data tp brkStart b ivs
    hne hb hchildren hpc hrun hsp hx23 hx19 hcl
  dsimp only at hloop
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 1180#64) hcl
  refine heapVecU8_seq_frame hloop ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨_, _, hstablem, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
    (memRegion data (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (nestedInputFreeBudget (children.map Prod.fst) b) ivsm sm ∗
      stackFrameAt s0.sp mallocngStackBytes ∗
      (((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ nestedEncodeSaveSlots s0.sp entry) ∗
      J.Block γ data (24 * children.length))) (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold nestedEncodeFreedStable nestedEncodeCleanupHighStable at hstablem
    simp_all
  have h22m : sm.readReg64 .x22 = 0#64 := by
    unfold nestedEncodeFreedStable nestedEncodeCleanupHighStable at hstablem
    simp_all
  have htail := nestedVec_encode_copied_outer_return hAlloc γ entry sm data tp brkStart children.length
    (nestedInputFreeBudget (children.map Prod.fst) b) ivsm (List.length_pos_iff.mpr hne)
    (by omega) hwf hdata hpcm hrunm (by simpa only [State.spAligned, hstablem.1] using hsp)
    (hstablem.2.2.1.trans hx20) h22m hvecm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_
  · rw [hstablem.1]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hp := hstablem.2.2.2.2.2.2.2.2.2.2.2
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hstablem.1] using hspf, hcsf, hproc, Entails.trans hR ?_⟩
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (24 * children.length)
        (nestedInputFreeBudget (children.map Prod.fst) b)) ivs ivsm s0 sm sf hno
    rw [hstablem.1]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv))

end CaseStudies.AlloyRlp.Proofs
