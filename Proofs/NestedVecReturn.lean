module

public import CaseStudies.AlloyRlp.Proofs.NestedVecPermuteComplete
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The ten saved words of the actual nested-decoder wrapper. -/
def nestedVecSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 80#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x26) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x24) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 136#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 144#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 152#64) ↦₆₄ entry.readReg64 .x19)

/-- Actual success-result arithmetic and stores, including reciprocal
multiplication for the 24-byte descriptor count, ABI/frame restoration and RET.
Every owned child and the outer allocation can remain framed throughout. -/
theorem pure_nestedVec_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity length total suffix : Nat) (payload : List UInt8)
    (hcap : capacity < 2^63) (hb : 24 * length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 668#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = data)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 capacity)
    (hx25 : s0.readReg64 .x25 = data + BitVec.ofNat 64 (24 * length))
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat capacity
          ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 80#64) 80)) := by
  have hsentinel : BitVec.ofNat 64 capacity + 1#64 ≠ 0#64 := by bv_arith
  have hdiff : data + BitVec.ofNat 64 (24 * length) - data = BitVec.ofNat 64 (24 * length) := by bv_arith
  have hshift : BitVec.ofNat 64 (24 * length) >>> 3 = BitVec.ofNat 64 (3 * length)  := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]
    have hsmall : 3 * length < 2^64 := by omega
    rw [Nat.mod_eq_of_lt hsmall]
    omega
  have hinverse : BitVec.ofNat 64 (3 * length) * 12297829382473034411#64 =
      BitVec.ofNat 64 length := by bv_arith
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 suffix =
      BitVec.ofNat 64 (total - suffix) := by bv_arith
  simp only [Reg.x1, Reg.x19, Reg.x20, Reg.x22, Reg.x23, Reg.x25, Reg.x27, Reg.x28]
    at hx1 hx19 hx20 hx22 hx23 hx25 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedVecSaved
  wp_steps
  rw [heap_record_success]
  unfold CalleeSavedPreserved MallocngProcPreserved
  rw [memRegion_split (s0.sp + 80#64) 8 72 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

end CaseStudies.AlloyRlp.Proofs
