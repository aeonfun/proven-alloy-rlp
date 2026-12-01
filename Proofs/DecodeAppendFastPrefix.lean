module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendInteger

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Validate an arbitrary canonical short integer prefix and its first digit
using the actual loop instructions. The remaining digits and suffix are
unrestricted; the width and complete extent are checked before the digit read. -/
theorem appendCore_integer_prefix [RlpTierCHeapPlaced] (s0 : State)
    (first digit : UInt8) (tail : List UInt8) (p : BitVec 64)
    (hp : 129 ≤ first.toNat ∧ first.toNat ≤ 136)
    (hfit : first.toNat - 128 ≤ (digit :: tail).length)
    (hnz : digit.toNat ≠ 0) (hcanonical : first.toNat = 129 → 128 ≤ digit.toNat)
    (hb : (first :: digit :: tail).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: tail).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 616#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: tail))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: tail).length ∧
        sf.readReg64 .x9 = p ∧ sf.readReg64 .x10 = BitVec.ofNat 64 (first.toNat - 128) ∧
        sf.readReg64 .x11 = p + 1#64 ∧ appendItemStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: tail))) := by
  have hf : first.toBitVec.toNat = first.toNat := rfl
  have hd : digit.toBitVec.toNat = digit.toNat := rfl
  have hfirstBound : first.toNat < 256 := first.toBitVec.isLt
  have hdigitBound : digit.toNat < 256 := digit.toBitVec.isLt
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hwidth : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthActual : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthNz : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 0#32 := by bv_arith
  have hwidthBound : (8#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128))) = false := by bv_arith
  have hremaining : (BitVec.ofNat 64 (first :: digit :: tail).length).ule
      (BitVec.ofNat 64 (first.toNat - 128)) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hdigitNz : BitVec.signExtend 32 digit.toBitVec ≠ 0#32 := by bv_bits
  simp only [Reg.x8] at hx8
  unfold appendItemStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  by_cases hone : first.toNat = 129
  · have hremainingOne : (BitVec.ofNat 64 (first :: digit :: tail).length).ule 1#64 = false := by
      simp only [List.length_cons] at *; bv_arith
    have hwone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) = 1#32 := by bv_arith
    have hdsign : (BitVec.signExtend 32 digit.toBitVec).getLsbD 31 = true := by
      have hc := hcanonical hone
      bv_bits
    wp_steps 16
    wp_done
  · have hwnone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
    wp_steps 16
    wp_done

/-- Out-of-fast-range widths and truncated short integers reach the real
outlined decoder call setup without reading a payload byte. List prefixes
also take this route, so the slow decoder supplies their exact error. -/
theorem appendCore_to_slow [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p : BitVec 64)
    (hp : 129 ≤ first.toNat)
    (hslow : 8 < first.toNat - 128 ∨ (first :: tail).length ≤ first.toNat - 128)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 552#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: tail))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length ∧
        sf.readReg64 .x9 = p ∧ appendItemStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: tail))) := by
  have hf : first.toBitVec.toNat = first.toNat := rfl
  have hbound : first.toNat < 256 := first.toBitVec.isLt
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hwidth : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthActual : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthNz : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 0#32 := by bv_arith
  simp only [Reg.x8] at hx8
  unfold appendItemStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  by_cases hw : 8 < first.toNat - 128
  · have hwidthBound : (8#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128))) = true := by bv_arith
    wp_steps 8
    wp_done
  · have hwidthBound : (8#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128))) = false := by bv_arith
    have hremaining : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.ofNat 64 (first.toNat - 128)) = true := by
      simp only [List.length_cons] at *; bv_arith
    wp_steps 10
    wp_done

end CaseStudies.AlloyRlp.Proofs
