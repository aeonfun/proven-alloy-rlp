module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorOuterReviewed
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual outer decoder scratch and saved registers while the capacity word
is still needed by the final free guard. -/
def nestedDecodeErrorSaved (sp : BitVec 64) (entry : State) (capacity : Nat) : SepProp :=
  memRegion sp 8 ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
    memRegion (sp + 16#64) 64 ∗ nestedVecSaved sp entry

theorem nestedDecodeErrorSaved_forget (sp : BitVec 64) (entry : State) (capacity : Nat) :
    nestedDecodeErrorSaved sp entry capacity ⊢ memRegion sp 80 ∗ nestedVecSaved sp entry := by
  unfold nestedDecodeErrorSaved
  rw [memRegion_split sp 8 72 (by decide), memRegion_split (sp + 8#64) 8 64 (by decide),
    show sp + 8#64 + 8#64 = sp + 16#64 by bv_arith]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_left (pointsTo64_entails_memRegion _ _))

/-- Final actual error-cleanup guard, original-pointer stock free, all
error-result stores and the complete160-byte saved frame through RET. -/
theorem nestedVec_error_outer_request_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data out tp brkStart : BitVec 64) (capacity index : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hlen : capacity < 2^64) (hi : index < 10)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * capacity)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl13.base + 276#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = data)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedDecodeErrorSaved s0.sp entry capacity ∗
        J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false (24 * capacity) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_outer_free_request s0 data capacity hpos hlen hpc hrun hsp hx20)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .lr = nestedPl13.base + 292#64 ∧
        sm.readReg64 .x21 = s0.readReg64 .x21 ∧ sm.readReg64 .x24 = s0.readReg64 .x24 ∧
        nestedDecodeCleanupStable s0 sm)
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity)) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion s0.sp 8 ∗ memRegion (s0.sp + 16#64) 64 ∗ nestedVecSaved s0.sp entry ∗
      J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
    (by unfold nestedDecodeErrorSaved; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hlrm, _, _, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2.2.2
  have htail := nestedVec_error_outer_free_return hAlloc γ entry sm data out tp brkStart
    capacity index b ivs hi hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp) h0m hlrm
    (hstablem.2.2.1.trans hx19) (hstablem.2.2.2.2.2.1.trans hx23)
    (hstablem.2.2.2.2.2.2.2.2.1.trans hx27)
    (hstablem.2.2.2.2.2.2.2.2.2.1.trans hx28)
    (hstablem.2.2.2.2.2.2.2.2.2.2.1.trans hv) hclm
  dsimp only at htail
  have hn : (data == 0#64) = false := by simpa using hdata
  rw [hn] at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hstablem.1]
    have hf : (s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity ∗
        (memRegion s0.sp 8 ∗ memRegion (s0.sp + 16#64) 64 ∗ nestedVecSaved s0.sp entry) ⊢
        memRegion s0.sp 80 ∗ nestedVecSaved s0.sp entry :=
      Entails.trans (by unfold nestedDecodeErrorSaved; sep_entail)
        (nestedDecodeErrorSaved_forget s0.sp entry capacity)
    refine Entails.trans (Q := (memRegion s0.sp 80 ∗ nestedVecSaved s0.sp entry) ∗
      J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5) ?_ ?_
    · apply Entails.trans (Q := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity ∗
        (memRegion s0.sp 8 ∗ memRegion (s0.sp + 16#64) 64 ∗ nestedVecSaved s0.sp entry)) ∗
        J.Block γ data (24 * capacity) ∗ memRegion data (24 * capacity) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
        (by sep_entail) (sepConj_mono_left hf)
    · simp only [MallocngFreeableBlock, hdata, ↓reduceIte] at hwf ⊢
      apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
      sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccount, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hstablem.1] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, Entails.trans hR ?_⟩
    rw [hstablem.1, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (24 * capacity) b) ivs s0 sm sf hvm.2.1]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
