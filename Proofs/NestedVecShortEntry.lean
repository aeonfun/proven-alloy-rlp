module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopLocals
public import CaseStudies.AlloyRlp.Proofs.NestedVecReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual fresh outer RawVec and preserved wrapper ABI at child-loop entry. -/
def nestedVecEntryRegs (entry sf : State) (out : BitVec 64) (total suffix : Nat) : Prop :=
  sf.sp = entry.sp - 160#64 ∧ sf.readReg64 .fp = entry.sp - 80#64 ∧
    sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = 24#64 ∧
    sf.readReg64 .x21 = BitVec.ofNat 64 total ∧ sf.readReg64 .x22 = BitVec.ofNat 64 suffix ∧
    sf.readReg64 .x27 = entry.readReg64 .x27 ∧ sf.readReg64 .x28 = entry.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

/-- All canonical nonempty short outer lists enter the real child loop with
an empty owned RawVec. The payload and outside suffix are arbitrary. -/
theorem pure_nestedVec_shortList_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hp : first.toNat = 192 + payload.length) (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (payload ++ suffix)).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 396#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 160#64) 160)
      (sepPost (fun sf => nestedVecEntryRegs s0 sf out (first :: (payload ++ suffix)).length suffix.length)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          nestedVecLoopLocals (s0.sp - 160#64) (p + 1#64) 8#64 0 0 payload.length ∗
          memRegion (s0.sp - 160#64) 8 ∗ memRegion (s0.sp - 112#64) 32 ∗
          nestedVecSaved (s0.sp - 160#64) s0)) := by
  have hpos : 0 < payload.length := List.length_pos_iff.mpr hn
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&& 255#64 =
      BitVec.ofNat 64 payload.length := by bv_bits
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hsub : (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64).ult
      (BitVec.ofNat 64 payload.length) = false := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.truncate 32 (BitVec.ofNat 64 payload.length) ≠ 0#32 := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
    simp only [List.length_cons, List.length_append]; bv_arith
  unfold inputBytes nestedVecEntryRegs nestedVecLoopLocals nestedVecSaved MallocngProcPreserved
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' (first | wp_done | wp_step)

end CaseStudies.AlloyRlp.Proofs
