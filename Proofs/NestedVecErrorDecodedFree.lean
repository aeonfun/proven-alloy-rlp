module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodedOwnership
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorChildFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One actual error-cleanup iteration for a grown child, including the real
stock free of the whole capacity, descriptor load, counter and cursor resume. -/
theorem nestedVec_error_decoded_free_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (a : TierCAllocation) (record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hc : 0 < a.capacity) (hb : a.capacity < 2^64)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 remaining)
    (hx21 : s0.readReg64 .x21 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 1 then 276#64 else 508#64)) s0
      (nestedDecodedChild J γ record values a ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = record + 32#64 ∧ nestedDecodeCleanupStable s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion record 24 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false a.capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  unfold nestedDecodedChild nestedChildGrowOld
  rw [if_neg (by omega : a.capacity ≠ 0)]
  apply SepWP.weaken_pre (P' :=
    ⌜(MallocngInitBlock J γ).pureWf a.data (a.capacity, values.map UInt8.toBitVec)⌝ ∗
      (((record ↦₆₄ BitVec.ofNat 64 a.capacity) ∗ ((record + 8#64) ↦₆₄ a.data)) ∗
        ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        (MallocngInitBlock J γ).interp a.data (a.capacity, values.map UInt8.toBitVec) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)) (by sep_entail)
  apply SepWP.pure_elim
  intro hwf
  have hdata := hwf.1
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_child_free_request s0 record a.data a.capacity hc hb hpc hrun hx21)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = a.data ∧ sm.readReg64 .lr = nestedPl13.base + 524#64 ∧
        sm.readReg64 .x21 = s0.readReg64 .x21 ∧ sm.readReg64 .x24 = s0.readReg64 .x24 ∧
        nestedDecodeCleanupStable s0 sm)
        ((record ↦₆₄ BitVec.ofNat 64 a.capacity) ∗ ((record + 8#64) ↦₆₄ a.data))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
      (MallocngFreeableBlock J γ).interp a.data a.capacity ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (heapU8_init_freeable J γ a.data a.capacity (values.map UInt8.toBitVec) hwf)))
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h0m, hlrm, h21m, h24m, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hfree := nestedVec_error_child_free hAlloc γ sm a.data (record + 8#64) tp brkStart
      a.capacity remaining b ivs hpos hrem hpcm hrunm
      (by simpa only [State.spAligned, hstablem.1] using hsp) h0m
      (h24m.trans hx24) (h21m.trans hx21) hlrm hclm
    dsimp only at hfree
    have hn : (a.data == 0#64) = false := by simpa using hdata
    rw [hn] at hfree
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hfree
      (F := (record ↦₆₄ BitVec.ofNat 64 a.capacity) ∗ ((record + 8#64) ↦₆₄ a.data) ∗
        ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)))) ?_
    · have hfw : (MallocngFreeableBlock J γ).pureWf a.data a.capacity := by
        simp only [MallocngFreeableBlock, hdata, ↓reduceIte]
        exact ⟨hwf.2.1, hwf.2.2.1⟩
      dsimp only [MallocngFreeableBlock] at hfw ⊢
      apply Entails.trans (Entails.pure_right hfw (Entails.refl _))
      rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm
        hstablem.2.2.2.2.2.2.2.2.2.2.2 hvm.2.2.1, hstablem.1]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨R', ⟨h24f, h21f, hstablef, haccount, hR'⟩, hR⟩
      refine ⟨h24f, by rw [h21f]; bv_arith,
        nestedDecodeCleanupStable_trans hstablem hstablef,
        heapVecU8_callAccounting_prefix hstablem.2.2.2.2.2.2.2.2.2.2.2 hvm.2.1 haccount,
        Entails.trans hR ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false a.capacity b) ivs s0 sm sf hvm.2.1, hstablem.1] at hR'
      apply Entails.trans (sepConj_mono_left hR')
      apply Entails.trans (Q := ((record ↦₆₄ BitVec.ofNat 64 a.capacity) ∗
          ((record + 8#64) ↦₆₄ a.data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngFreeBudget false a.capacity b) ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)
        (by sep_entail) (sepConj_mono_left (nestedDecoded_record_forget record a.data a.capacity values.length))

end CaseStudies.AlloyRlp.Proofs
