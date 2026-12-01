module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeWrite

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The saved suffix, excluding all six writable encoder scratch words. -/
def wordEncodeSaveSlots (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 48#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x28) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x27) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x26) ∗ ((sp + 88#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x24) ∗ ((sp + 104#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 120#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 136#64) ↦₆₄ entry.readReg64 .x19)

theorem wordEncodeSaved_slots (sp : BitVec 64) (entry : State) :
    wordEncodeSaved sp entry = memRegion sp 48 ∗ wordEncodeSaveSlots sp entry := rfl

theorem encodeVecU64Result_model (values : List (BitVec 64)) :
    encodeVecU64Result (values.map BitVec.toNat) =
      ⟨encodeListU64 (values.map BitVec.toNat),
        headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values, 0, 0⟩ := by
  simp only [encodeVecU64Result, heapByteResult, encodeVecU64, encodeListU64_model,
    List.length_append, u64Payload_length]
  rfl

@[simp, arm64_norm, wp_norm] theorem wordEncode_free_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 400#64 + (nestedPl14.ρ "free" - nestedPl14.base - 400#64) =
      nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl14.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual five result stores and the original copy-pointer stock free
request. The success branch follows from the exact signed allocation size. -/
theorem pure_tierCVecU64_encode_result_request [RlpTierCHeapPlaced] (s0 : State)
    (out data copy : BitVec 64) (length size : Nat)
    (hpos : 0 < length) (hb : length < 2^64) (hsize : size < 2^63)
    (hpc : s0.pc = nestedPl14.base + 360#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = copy) (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 size) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 21) s0
      (memRegion out 40 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data))
      (sepPost (fun sf => sf.readReg64 .x0 = copy ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .lr = nestedPl14.base + 404#64 ∧ wordEncodeHeaderStable s0 sf)
        (pointsToBytes out ((heapRecord data.toNat size ⟨[], size, 0, 0⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  have hnoterr : BitVec.ofNat 64 size + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.x19, Reg.x20, Reg.x22] at hx19 hx20 hx22
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold wordEncodeHeaderStable MallocngProcPreserved
  wp_steps
  rw [heap_record_success]
  wp_done

/-- Actual post-free epilogue restores every saved register, the full
144-byte frame and the return address. -/
theorem pure_tierCVecU64_encode_return [RlpTierCHeapPlaced] (entry s0 : State)
    (hpc : s0.pc = nestedPl14.base + 404#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx21 : s0.readReg64 .x21 = 0#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      (wordEncodeSaveSlots s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion (s0.sp + 48#64) 96)) := by
  simp only [Reg.x21] at hx21
  unfold wordEncodeSaveSlots
  wp_steps
  rw [memRegion_split (s0.sp + 48#64) 8 88 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
