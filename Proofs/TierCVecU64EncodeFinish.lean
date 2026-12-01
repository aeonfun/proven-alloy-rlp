module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFree
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual nonempty success-record stores, stock temporary-copy free and
complete ABI epilogue. The initialized output and its token remain framed.
No allocator-success or OOM-exclusion premise occurs in this free-only suffix. -/
theorem tierCVecU64_encode_finish [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (out data copy tp brkStart : BitVec 64)
    (size : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : values.length < 2^64) (hsize : size < 2^63)
    (hcopy : copy ≠ 0#64) (halign : 16 ∣ copy.toNat)
    (hwrap : copy.toNat + 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 360#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = copy) (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 size)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 40 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        wordEncodeSaveSlots s0.sp entry ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
        J.Block γ copy (8 * values.length) ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          memRegion (s0.sp + 48#64) 96 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false (8 * values.length) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_result_request s0 out data copy values.length size
      (List.length_pos_iff.mpr hne) hb hsize hpc hrun hsp hx19 hx20 hx22)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧ sm.readReg64 .x0 = copy ∧
        sm.readReg64 .x21 = 0#64 ∧ sm.readReg64 .lr = nestedPl14.base + 404#64 ∧
        wordEncodeHeaderStable s0 sm)
        (pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := wordEncodeSaveSlots s0.sp entry ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
      J.Block γ copy (8 * values.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, h21m, hlrm, hstablem⟩
  have hspm : sm.sp = s0.sp := hstablem.1
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2
  have hvm0 : calleeSavedVRegs sm = calleeSavedVRegs entry := hstablem.2.2.2.2.2.1.trans hv
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfree := tierCVecU64_encode_free_return hAlloc γ entry sm copy tp brkStart
    (8 * values.length) b ivs hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h0m h21m hlrm hvm0 hclm
  dsimp only at hfree
  have hnull : (copy == 0#64) = false := by simp [hcopy]
  rw [hnull] at hfree
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hfree
    (F := pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data)))) ?_
  · have hmem : pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ⊢
        memRegion copy (8 * values.length) := by
      simpa only [List.length_map, u64Slice_length] using
        pointsToBytes_entails_memRegion copy ((u64Slice values).map UInt8.toBitVec)
    have hwf : (MallocngFreeableBlock J γ).pureWf copy (8 * values.length) := by
      simp only [hcopy, ↓reduceIte]; exact ⟨halign, hwrap⟩
    rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    apply Entails.trans (Q :=
      memRegion copy (8 * values.length) ∗ J.Block γ copy (8 * values.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ wordEncodeSaveSlots s0.sp entry ∗
      pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data))
      (Entails.trans (by sep_entail) (sepConj_mono_left hmem))
    apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
    dsimp only [MallocngFreeableBlock]
    simp only [hcopy, ↓reduceIte]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨R, ⟨h0f, hspf, hcsf, hprocf, haccount, hR⟩, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (8 * values.length) b) ivs s0 sm sf hvm.2.1, hspm] at hR
    exact Entails.trans hQ (Entails.trans (sepConj_mono_left hR) (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
