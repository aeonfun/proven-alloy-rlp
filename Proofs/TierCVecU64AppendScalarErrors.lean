module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarErrors
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendErrorReturn
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendSlow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The active Result pointer and original saved ABI remain available at
scalar failure. Error ordinal and scalar temporaries may change. -/
def tierCU64AppendErrorStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Literal zero reaches cleanup before any cursor update or push. -/
theorem pure_tierCVecU64_append_zero_error [RlpTierCHeapPlaced] (s0 : State)
    (vec p data : BitVec 64) (capacity length : Nat) (rest : List UInt8)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (0 :: rest).length ∗
        inputBytes p (0 :: rest))
      (sepPost (fun sf => sf.readReg64 .x19 = 1#64 ∧ tierCU64AppendErrorStable s0 sf)
        (tierCU64AppendLocals s0.sp vec p data capacity length (0 :: rest).length ∗
          inputBytes p (0 :: rest))) := by
  simp only [Reg.x19] at hx19
  unfold tierCU64AppendLocals tierCU64AppendErrorStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' (first | wp_done | wp_step)

/-- The noncanonical 0x81 child reaches the real error cleanup branch. -/
theorem pure_tierCVecU64_append_besu_error [RlpTierCHeapPlaced] (s0 : State)
    (vec p data : BitVec 64) (capacity length : Nat) (second : UInt8) (rest : List UInt8)
    (hs : second.toNat < 128) (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = 1#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: rest).length) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (129 :: second :: rest).length ∗
        inputBytes p (129 :: second :: rest))
      (sepPost (fun sf => sf.readReg64 .x19 = 3#64 ∧ tierCU64AppendErrorStable s0 sf)
        (tierCU64AppendLocals s0.sp vec p data capacity length (129 :: second :: rest).length ∗
          inputBytes p (129 :: second :: rest))) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have hfit : (BitVec.ofNat 64 (129 :: second :: rest).length).ule 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hfitActual : (BitVec.ofNat 64 (129 :: second :: rest).length).ule
      (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = false := by
    simpa using hfit
  simp only [Reg.x8] at hx8
  simp only [Reg.x19] at hx19
  unfold tierCU64AppendLocals tierCU64AppendErrorStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' (first | wp_done | wp_step)

/-- Leading-zero rejection for every complete payload width two through
eight, with arbitrary existing capacity and initialized prefix. -/
theorem pure_tierCVecU64_append_leading_zero_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (rest : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hp : 130 ≤ first.toNat ∧ first.toNat ≤ 136)
    (hf : first.toNat - 128 ≤ rest.length + 1)
    (hb : (first :: 0 :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = 1#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: 0 :: rest).length) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: 0 :: rest).length ∗
        inputBytes p (first :: 0 :: rest))
      (sepPost (fun sf => sf.readReg64 .x19 = 1#64 ∧ tierCU64AppendErrorStable s0 sf)
        (tierCU64AppendLocals s0.sp vec p data capacity length (first :: 0 :: rest).length ∗
          inputBytes p (first :: 0 :: rest))) := by
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  have hbig : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = false := by bv_arith
  have hfit : (BitVec.ofNat 64 (first :: 0 :: rest).length).ule
      (BitVec.ofNat 64 (first.toNat - 128)) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hone : BitVec.ofNat 32 (first.toNat - 128) ≠ 1#32 := by bv_arith
  have hlow64 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hbigActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
    rw [hlow64]; bv_arith
  have hfitActual : (BitVec.ofNat 64 (first :: 0 :: rest).length).ule
      (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
    rw [hlow64]; exact hfit
  simp only [Reg.x8] at hx8
  simp only [Reg.x19] at hx19
  unfold tierCU64AppendLocals tierCU64AppendErrorStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' (first | wp_done | wp_step)

end CaseStudies.AlloyRlp.Proofs
