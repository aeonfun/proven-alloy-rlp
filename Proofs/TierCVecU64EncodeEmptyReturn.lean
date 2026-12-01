module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Encode

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real successful output malloc return for empty input: the exact canonical
byte c0, five HeapOut words, all saved registers, 144-byte frame and RET.
The allocation token and allocator environment remain in the spatial frame. -/
theorem tierCVecU64_encode_empty_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 240#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = 0#64) (hx22 : s0.readReg64 .x22 = 1#64)
    (hx24 : s0.readReg64 .x24 = 0#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      (wordEncodeSaved s0.sp entry ∗ memRegion out 40 ∗ memRegion data 1)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 144 ∗ pointsToBytes out
          ((heapRecord data.toNat 1 (encodeVecU64Result [])).map UInt8.toBitVec) ∗
          pointsToBytes data [0xc0#8])) := by
  simp only [Reg.x0, Reg.x19, Reg.x21, Reg.x22, Reg.x24] at hx0 hx19 hx21 hx22 hx24
  wp_conv_pre =>
    unfold wordEncodeSaved
    rw [memRegion_split s0.sp 8 40 (by decide),
      memRegion_split (s0.sp + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide),
      memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  have hempty : encodeVecU64Result [] = ⟨[192], 1, 0, 0⟩ := by decide
  rw [hempty, heap_record_success,
    memRegion_split s0.sp 8 136 (by decide),
    memRegion_split (s0.sp + 8#64) 8 128 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 120 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 112 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 104 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 96 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
