module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem wordEncode_scratch_forget (sp data : BitVec 64) (length size : Nat) :
    memRegion sp 8 ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((sp + 24#64) ↦₆₄ data) ∗
      ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 size) ∗ memRegion (sp + 40#64) 8 ∗
      memRegion (sp + 48#64) 96 ⊢ memRegion sp 144 := by
  rw [memRegion_split sp 48 96 (by decide), memRegion_split sp 8 40 (by decide),
    memRegion_split (sp + BitVec.ofNat 64 8) 8 32 (by decide),
    memRegion_split (sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 24 (by decide),
    memRegion_split (sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 16 (by decide),
    memRegion_split (sp + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8 (by decide)]
  have h16 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_arith
  have h24 : sp + 16#64 + 8#64 = sp + 24#64 := by bv_arith
  have h32 : sp + 24#64 + 8#64 = sp + 32#64 := by bv_arith
  have h40 : sp + 32#64 + 8#64 = sp + 40#64 := by bv_arith
  simp only [h16, h24, h32, h40, sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono (pointsTo64_entails_memRegion _ _)
        (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))))

/-- Complete nonempty encoder after output allocation: canonical output
writing, result stores, real stock copy free and RET. Both allocation tokens
are present at entry; the copy token is consumed and output token transferred.
This continuation does not assume any allocator outcome. -/
theorem tierCVecU64_encode_write_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (out data copy tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hdata : data ≠ 0#64) (hcopy : copy ≠ 0#64) (halign : 16 ∣ copy.toNat)
    (hwrap : copy.toNat + 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 240#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = copy) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values))
    (hx23 : s0.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length))
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      (wordEncodeSaved s0.sp entry ∗ memRegion out 40 ∗ memRegion data size ∗ J.Block γ data size ∗
        pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗ J.Block γ copy (8 * values.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord data.toNat size
            (encodeVecU64Result (values.map BitVec.toNat))).map UInt8.toBitVec) ∗
          pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec) ∗
          J.Block γ data size ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false (8 * values.length) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
  have hwrite := tierCVecU64_encode_write s0 values data copy hne hb (by omega) hdata
    hpc hrun hsp hfp hx0 hx20 hx21 hx22 hx23 hx24 hcl
  dsimp only at hwrite
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 360#64) hcl
  refine SepWP.bind_sepPost hwrite
    (F := memRegion s0.sp 8 ∗ wordEncodeSaveSlots s0.sp entry ∗ memRegion out 40 ∗
      J.Block γ data size ∗ J.Block γ copy (8 * values.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · rw [wordEncodeSaved_slots, memRegion_split s0.sp 8 40 (by decide)]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h22m, hstablem⟩
    have hspm : sm.sp = s0.sp := hstablem.1
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2
    have hvm0 : calleeSavedVRegs sm = calleeSavedVRegs entry := hstablem.2.2.2.2.2.1.trans hv
    apply SepWP.done hpcm hrunm
    intro hclm
    have hfinish := tierCVecU64_encode_finish hAlloc γ entry sm values out data copy tp brkStart
      size b ivs hne (by omega) hsize hcopy halign hwrap hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp)
      (hstablem.2.2.1.trans hx19) (hstablem.2.2.2.1.trans hx20) h22m hvm0 hclm
    dsimp only at hfinish
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hfinish
      (F := memRegion s0.sp 8 ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 size) ∗
        memRegion (s0.sp + 40#64) 8 ∗ J.Block γ data size ∗
        pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec)))) ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨R, ⟨h0f, hspf, hcsf, hprocf, haccount, hR⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
        heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false (8 * values.length) b) ivs s0 sm sf hvm.2.1, hspm] at hR
      apply Entails.trans (sepConj_mono_left hR)
      have hrecord : pointsToBytes out ((heapRecord data.toNat size
          (encodeVecU64Result (values.map BitVec.toNat))).map UInt8.toBitVec) =
          pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) := by
        rw [encodeVecU64Result_model]
        rfl
      rw [hrecord]
      refine Entails.trans ?_ (sepConj_mono_left (wordEncode_scratch_forget s0.sp data values.length size))
      sep_entail

end CaseStudies.AlloyRlp.Proofs
