module

public import CaseStudies.AlloyRlp.Proofs.NestedVecCopiedFree
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeFreedStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    nestedEncodeCleanupHighStable s0 sf

theorem nestedEncodeFreedStable_trans {s0 sm sf : State}
    (hm : nestedEncodeFreedStable s0 sm) (hf : nestedEncodeFreedStable sm sf) :
    nestedEncodeFreedStable s0 sf := by
  unfold nestedEncodeFreedStable nestedEncodeCleanupHighStable MallocngProcPreserved at *
  simp_all

/-- Complete real cleanup of one nonempty copied child, from descriptor load
through stock free and the actual counter/cursor resume. The exact child block
and all initialized bytes are consumed, leaving the 24 descriptor bytes owned. -/
theorem nestedVec_encode_copied_free_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (record data tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : values.length < 2^64)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1160#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 remaining)
    (hx19 : s0.readReg64 .x19 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if remaining = 1 then 1180#64 else 1160#64)) s0
      (nestedInputCopiedChild J γ record data values ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x23 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x19 = record + 32#64 ∧ nestedEncodeFreedStable s0 sf ∧
        (Q ⊢ memRegion record 24 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false values.length b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  unfold nestedInputCopiedChild
  rw [if_neg hne]
  apply SepWP.weaken_pre (P' :=
    ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64⌝ ∗
      (((record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data)) ∗
        ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        J.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)) (by sep_entail)
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap⟩
  have hmem : pointsToBytes data (values.map UInt8.toBitVec) ⊢ memRegion data values.length := by
    simpa only [List.length_map] using pointsToBytes_entails_memRegion data (values.map UInt8.toBitVec)
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC15.rebase nestedPl15.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_encode_child_free_request s0 record data values.length
      (List.length_pos_iff.mpr hne) hb hpc hrun hx19)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .lr = nestedPl15.base + 1176#64 ∧
        nestedEncodeCleanupStable s0 sm)
        ((record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
      J.Block γ data values.length ∗ memRegion data values.length ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · apply sepConj_mono_right
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hmem))
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h0m, hlrm, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hfree := nestedVec_encode_child_free hAlloc γ sm data (record + 8#64) tp brkStart
      values.length remaining b ivs hpos hrem hpcm hrunm
      (by simpa only [State.spAligned, hstablem.1] using hsp) h0m
      (hstablem.2.2.2.2.1.trans hx23) (hstablem.2.2.2.2.2.1.trans hx19) hlrm hclm
    dsimp only at hfree
    have hn : (data == 0#64) = false := by simpa using hdata
    rw [hn] at hfree
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hfree
      (F := (record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data) ∗
        ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)))) ?_
    · simp only [MallocngFreeableBlock, hdata, ↓reduceIte]
      apply Entails.trans (Entails.pure_right (show 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 from
        ⟨halign, hwrap⟩) (Entails.refl _))
      rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm
        hstablem.2.2.2.2.2.2.2.2.2.2.2.2.2 hvm.2.2.1, hstablem.1]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨R', ⟨h21f, h22f, hspf, hfpf, h19f, h20f, hhighf, _, hR'⟩, hR⟩
      have hstable : nestedEncodeFreedStable s0 sf := by
        unfold nestedEncodeFreedStable nestedEncodeCleanupStable nestedEncodeCleanupHighStable
          MallocngProcPreserved at *
        simp_all
      refine ⟨h21f, by rw [h22f]; bv_arith, hstable, Entails.trans hR ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false values.length b) ivs s0 sm sf hvm.2.1, hstablem.1] at hR'
      apply Entails.trans (sepConj_mono_left hR')
      apply Entails.trans (Q := ((record ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngFreeBudget false values.length b) ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)
        (by sep_entail) (sepConj_mono_left (nestedCopied_record_forget record data values.length))

end CaseStudies.AlloyRlp.Proofs
