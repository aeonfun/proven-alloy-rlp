module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapBytesEncodeStable (entry sf : State) : Prop :=
  sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧
  sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

def heapBytesEncodeRecord (out data : BitVec 64) (length capacity : Nat) : SepProp :=
  (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
  ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
  ((out + 24#64) ↦₆₄ 0#64) ∗ ((out + 32#64) ↦₆₄ 0#64)

/-- The normal record stores and all six restore instructions through RET.
The error-table path is excluded by the established capacity bound. -/
theorem heapBytesEncode_pure_return [RlpHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (length header capacity : Nat)
    (hcap : capacity < 2^63)
    (hpc : s0.pc = heapPl13.base + 196#64) (hrun : s0.status = .Running)
    (hspa : entry.spAligned = true)
    (hsp : s0.sp = entry.sp - 112#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 header)
    (hstable : heapBytesEncodeStable entry s0) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
        (heapBytesEncodeRecord out data (header + length) capacity ∗
          memRegion (entry.sp - 112#64) 112)) := by
  have hne : BitVec.ofNat 64 capacity ≠ 18446744073709551615#64 := by bv_arith
  simp only [Reg.x19, Reg.x20, Reg.x22, Reg.x23, Reg.x24] at hx19 hx20 hx22 hx23 hx24
  unfold heapBytesEncodeStable MallocngProcPreserved at hstable
  rcases hstable with ⟨h26, h27, h28, hv, hp⟩
  unfold heapBytesEncodeFrame heapBytesEncodeSaved heapBytesEncodeRecord
    CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split_sub entry.sp 112 32 80,
    memRegion_split_sub entry.sp 80 8 72, memRegion_split_sub entry.sp 72 8 64,
    memRegion_split_sub entry.sp 64 8 56, memRegion_split_sub entry.sp 56 8 48,
    memRegion_split_sub entry.sp 48 8 40, memRegion_split_sub entry.sp 40 8 32,
    memRegion_split_sub entry.sp 32 8 24, memRegion_split_sub entry.sp 24 8 16,
    memRegion_split_sub entry.sp 16 8 8]
  wp_done

end CaseStudies.AlloyRlp.Proofs
