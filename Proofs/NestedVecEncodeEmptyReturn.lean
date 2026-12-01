module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWriteReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual empty result stores, both zero-capacity cleanup skips, all saved
register loads and RET. There is no free or allocator success premise. -/
theorem pure_nestedVec_encode_finish_empty [RlpTierCHeapPlaced] (entry s0 : State)
    (out data copy : BitVec 64)
    (hpc : s0.pc = nestedPl15.base + 1068#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = 1#64) (hx23 : s0.readReg64 .x23 = 0#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((memRegion out 40 ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
        ((s0.sp + 48#64) ↦₆₄ 1#64) ∗ ((s0.sp + 56#64) ↦₆₄ data)) ∗
        ((s0.sp + 24#64) ↦₆₄ 0#64) ∗ nestedEncodeSaveSlots s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 24#64) ↦₆₄ 0#64) ∗ ((s0.sp + 48#64) ↦₆₄ 1#64) ∗
          ((s0.sp + 56#64) ↦₆₄ data) ∗ memRegion (s0.sp + 80#64) 96)) := by
  simp only [Reg.fp, Reg.x21, Reg.x23] at hfp hx21 hx23
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    unfold nestedEncodeSaveSlots
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  rw [show encodeVecVecU8Result [] = ⟨[192], 1, 0, 0⟩ from rfl, heap_record_success,
    memRegion_split (s0.sp + 80#64) 8 88 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- Entire actual empty encoder after output malloc return. Canonical c0,
the exact HeapOut record, all 176 scratch bytes and the ABI are returned. -/
theorem nestedVec_encode_empty_write_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data copy : BitVec 64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = 1#64) (hx23 : s0.readReg64 .x23 = 0#64)
    (hx24 : s0.readReg64 .x24 = copy) (hx25 : s0.readReg64 .x25 = copy)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedEncodeCopiedSaved s0.sp entry copy 0 ∗ memRegion out 40 ∗ memRegion data 1)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 176 ∗
          pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
          pointsToBytes data [192#8])) := by
  have hwrite := nestedVec_encode_write_empty s0 data copy out hdata hpc hrun hsp hfp
    hx0 hx19 hx21 hx23 hx24 hx25
  refine SepWP.bind_sepPost hwrite
    (F := memRegion s0.sp 8 ∗ ((s0.sp + 24#64) ↦₆₄ 0#64) ∗
      ((s0.sp + 32#64) ↦₆₄ copy) ∗ ((s0.sp + 40#64) ↦₆₄ 0#64) ∗
      nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40) ?_ ?_
  · unfold nestedEncodeCopiedSaved
    rw [memRegion_split s0.sp 8 16 (by decide), memRegion_split (s0.sp + 8#64) 8 8 (by decide),
      memRegion_split (s0.sp + 48#64) 24 8 (by decide)]
    have h16 : s0.sp + 8#64 + 8#64 = s0.sp + 16#64 := by bv_arith
    have h72 : s0.sp + 48#64 + 24#64 = s0.sp + 72#64 := by bv_arith
    rw [h16, h72]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h21m, hstablem⟩
    have hspm : sm.sp = s0.sp := hstablem.1
    have hfinish := nestedEncode_lift_pure (pure_nestedVec_encode_finish_empty entry sm out data copy
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (by rw [hstablem.2.1, hfp, hspm]) h21m (hstablem.2.2.1.trans hx23)
      (hstablem.2.2.2.2.1.trans hv))
    refine SepWP.done_sepPost hfinish
      (F := memRegion s0.sp 8 ∗ ((s0.sp + 32#64) ↦₆₄ copy) ∗ ((s0.sp + 40#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 64#64) ↦₆₄ 1#64) ∗ memRegion (s0.sp + 72#64) 8 ∗ (data ↦₈ 192#8)) ?_ ?_ ?_
    · rw [hspm]
      sep_entail
    · intro sf _ _ hf
      rcases hf with ⟨hvf, h0f, hspf, hcsf, hprocf⟩
      have hprocm := hstablem.2.2.2.2.2
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      exact ⟨hvm.trans hvf, h0f, by simpa only [hspm] using hspf, hcsf, hproc⟩
    · rw [hspm]
      simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      refine Entails.trans ?_ (sepConj_mono_left
        (nestedEncode_scratch_forget s0.sp out copy data 0 1))
      sep_entail

end CaseStudies.AlloyRlp.Proofs
