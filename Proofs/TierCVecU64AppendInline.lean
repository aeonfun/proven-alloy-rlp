module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPush
public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/- Stop byte-accumulation stepping at the actual insertion/growth cutpoint. -/
open Lean Elab Tactic Meta in
elab "wp_append_to_target" : tactic => do
  let (_, target, pc) ← ProofLib.getSepWPStateAndPC
  if !(← ProofLib.pcReachedTarget pc target) then
    evalTactic (← `(tactic| wp_steps))

/-- The actual one-byte canonical paths, including the integer zero encoding,
reach the common store cutpoint without calling the allocator. -/
theorem tierCVecU64_append_inline_one [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (rest : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hp : 0 < first.toNat ∧ first.toNat ≤ 128)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: rest).length) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 396#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: rest).length ∗
        inputBytes p (first :: rest))
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (if first.toNat = 128 then 0 else first.toNat) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf)
        (tierCU64AppendLocals s0.sp vec (p + 1#64) data capacity length rest.length ∗
          inputBytes p (first :: rest))) := by
  have hnecap : BitVec.ofNat 64 length ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: rest).length - 1#64 =
      BitVec.ofNat 64 rest.length := by simp only [List.length_cons]; bv_arith
  simp only [Reg.x2, Reg.x8, Reg.x22] at hx2 hx8
  by_cases hz : first.toNat = 128
  · have he : first = 128 := UInt8.toNat_inj.mp hz
    subst first
    unfold tierCU64AppendLocals tierCU64AppendStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons, show (128 : UInt8).toNat = 128 from rfl, ite_true]
    wp_steps
    wp_done
  · have hlit : first.toNat < 128 := by omega
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
    have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_bits
    have hnz : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) ≠ 0#32 := by bv_arith
    unfold tierCU64AppendLocals tierCU64AppendStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons, hz, ite_false]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
