module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Entry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual success epilogue, starting at the item loop's existing PC692
cutpoint. The allocation, initialized bytes and allocator environment remain
in the caller's frame; this theorem only transfers the raw parts to HeapOut
and recovers the entire 144-byte stack frame and the saved ABI registers. -/
theorem heapVecU64_return [RlpHeapPlaced] (entry s0 : State)
    (out cursor data : BitVec 64) (capacity length total suffix : Nat)
    (payload : List UInt8) (hcap : capacity < 2^63) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl11.base + 692#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 suffix)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU64LoopLocals s0.sp cursor data capacity length 0 ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec))) := by
  have hsentinel : BitVec.ofNat 64 capacity + 1#64 ≠ 0#64 := by bv_arith
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 suffix =
      BitVec.ofNat 64 (total - suffix) := by bv_arith
  simp only [Reg.x1, Reg.x19, Reg.x21, Reg.x22, Reg.x26, Reg.x27, Reg.x28]
    at hx1 hx19 hx21 hx22 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64LoopLocals heapU64SavedRegs
  wp_steps
  rw [heap_record_success,
    memRegion_split s0.sp 8 136 (by decide),
    memRegion_split (s0.sp + 8#64) 8 128 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 120 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 112 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 104 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done


end CaseStudies.AlloyRlp.Proofs
