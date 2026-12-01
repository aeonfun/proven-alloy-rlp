module

public import CaseStudies.AlloyRlp.Proofs.HeapStringPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def heapStringSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 48#64) ↦₆₄ entry.readReg64 .fp) ∗
  ((sp + 56#64) ↦₆₄ entry.readReg64 .lr) ∗
  ((sp + 64#64) ↦₆₄ entry.readReg64 .x23) ∗ memRegion (sp + 72#64) 8 ∗
  ((sp + 80#64) ↦₆₄ entry.readReg64 .x22) ∗
  ((sp + 88#64) ↦₆₄ entry.readReg64 .x21) ∗
  ((sp + 96#64) ↦₆₄ entry.readReg64 .x20) ∗
  ((sp + 104#64) ↦₆₄ entry.readReg64 .x19)

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual common success tail after memcpy or the empty sentinel branch.
All output stores, saved registers, frame recovery and RET are included. -/
theorem heapString_success_return [RlpHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (payload : List UInt8) (total consumed : Nat)
    (hc : consumed ≤ total)
    (hpc : s0.pc = heapPl10.base + 164#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload.length)
    (hx22 : s0.readReg64 .x22 = data)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 40 ∗ memRegion s0.sp 16 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (total - consumed)) ∗
        memRegion (s0.sp + 24#64) 24 ∗ heapStringSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat payload.length
          ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec) ∗
          memRegion s0.sp 112)) := by
  have hcons : BitVec.ofNat 64 total - BitVec.ofNat 64 (total - consumed) =
      BitVec.ofNat 64 consumed := by bv_omega
  simp only [Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapStringSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  rw [heap_record_success]
  wp_done

end CaseStudies.AlloyRlp.Proofs
