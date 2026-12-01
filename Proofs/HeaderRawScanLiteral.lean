module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawNoAlloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Registers carrying the caller, outer payload and first-pass loop state. -/
def rawScanStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x8 = s0.readReg64 .x8 ∧ sf.readReg64 .x10 = s0.readReg64 .x10 ∧
  sf.readReg64 .x11 = s0.readReg64 .x11 ∧ sf.readReg64 .x12 = s0.readReg64 .x12 ∧
  sf.readReg64 .x13 = s0.readReg64 .x13 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
  sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
  sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x29 = s0.readReg64 .x29 ∧
  sf.readReg64 .lr = s0.readReg64 .lr ∧
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Literal item header in the real first pass. The input byte is borrowed
and returned unchanged; no stack or allocator ownership is needed here. -/
theorem raw_scan_literal_header [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 836#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf Q => rawScanStable s0 sf ∧
        sf.readReg64 .x9 = s0.readReg64 .x8 ∧
        sf.readReg64 .x15 = s0.readReg64 .x13 ∧ sf.readReg64 .x14 = 1#64 ∧
        (Q ⊢ inputBytes (s0.readReg64 .x13) (first :: tail))) := by
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 6 wp_step
  unfold rawScanStable MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
