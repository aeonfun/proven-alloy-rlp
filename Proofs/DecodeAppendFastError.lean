module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastPrefix
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers needed by the error epilogue and its caller's saved frame.
Error discriminants and temporary scalar registers may change. -/
def appendErrorStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- The literal zero integer is rejected before changing the payload cursor
or existing vector. The original detail word is irrelevant to the wrapper's
public error result and remains unconstrained. -/
theorem appendCore_item_zero [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (tail : List UInt8)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (0 :: tail : List UInt8).length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (0 :: tail))
      (sepPost (fun sf => sf.readReg64 .x19 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (0 :: tail : List UInt8).length ∧ appendErrorStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (0 :: tail))) := by
  simp only [Reg.x8, Reg.x19] at hx8 hx19
  unfold appendErrorStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 6
  wp_done

/-- Reject the Besu-class `81 b` encoding with a sub-128 digit through the
actual core error branch, retaining every preceding successful append. -/
theorem appendCore_item_81_noncanonical [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (digit : UInt8) (tail : List UInt8) (hd : digit.toNat < 128)
    (hb : (129 :: digit :: tail : List UInt8).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: digit :: tail : List UInt8).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (129 :: digit :: tail))
      (sepPost (fun sf => sf.readReg64 .x19 = 3#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (129 :: digit :: tail : List UInt8).length ∧
        appendErrorStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (129 :: digit :: tail))) := by
  have hv : digit.toBitVec.toNat = digit.toNat := rfl
  have hsign : (BitVec.signExtend 32 digit.toBitVec).getLsbD 31 = false := by bv_bits
  have hfit : (BitVec.ofNat 64 (129 :: digit :: tail : List UInt8).length).ule 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hwidth : BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64 = 1#64 := by decide
  have hfitActual : (BitVec.ofNat 64 (129 :: digit :: tail : List UInt8).length).ule
      (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = false := by rw [hwidth]; exact hfit
  simp only [Reg.x8] at hx8
  unfold appendErrorStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 18
  wp_done

/-- A zero first digit of a complete two-to-eight-byte integer follows the
real leading-zero branch. The vector and payload cursor remain unchanged. -/
theorem appendCore_item_leading_zero [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p : BitVec 64)
    (hp : 130 ≤ first.toNat ∧ first.toNat ≤ 136)
    (hfit : first.toNat - 128 ≤ (0 :: tail : List UInt8).length)
    (hb : (first :: 0 :: tail).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: 0 :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: 0 :: tail))
      (sepPost (fun sf => sf.readReg64 .x19 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (first :: 0 :: tail).length ∧ appendErrorStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: 0 :: tail))) := by
  have hf : first.toBitVec.toNat = first.toNat := rfl
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hwidth : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthActual : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hwidthNz : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 0#32 := by bv_arith
  have hwidthBound : (8#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128))) = false := by bv_arith
  have hwidthNone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
  have hremaining : (BitVec.ofNat 64 (first :: 0 :: tail).length).ule
      (BitVec.ofNat 64 (first.toNat - 128)) = false := by
    simp only [List.length_cons] at *; bv_arith
  simp only [Reg.x8, Reg.x19] at hx8 hx19
  unfold appendErrorStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 15
  wp_done

/-- Pure reviewed-model classification for the literal-zero machine branch. -/
theorem append_item_zero_model (tail : List UInt8) :
    decodeU64 (0 :: tail) = .error (.header .leadingZero) := by
  simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, Except.mapError,
    Except.bind, Bind.bind]

/-- The fast-path single-byte canonicality error has the same precedence
as the independent header model, for every later payload suffix. -/
theorem append_item_81_noncanonical_model (digit : UInt8) (tail : List UInt8)
    (hd : digit.toNat < 128) :
    decodeU64 (129 :: digit :: tail) = .error (.header .nonCanonicalSingleByte) := by
  simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, hd, Except.mapError,
    Except.bind, Bind.bind]

end CaseStudies.AlloyRlp.Proofs
