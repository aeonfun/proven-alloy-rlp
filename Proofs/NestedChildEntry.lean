module

public import CaseStudies.AlloyRlp.Proofs.NestedChildReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Child ABI and empty RawVec established before its first scalar decode. -/
def nestedChildEntryRegs (entry sf : State) (out slice : BitVec 64) (remaining : Nat) : Prop :=
  sf.sp = entry.sp - 128#64 ∧ sf.readReg64 .fp = entry.sp - 48#64 ∧
    sf.readReg64 .x0 = out ∧ sf.readReg64 .x1 = slice ∧
    sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
    sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x21 = out ∧
    sf.readReg64 .x23 = entry.readReg64 .x23 ∧
    sf.readReg64 .x24 = entry.readReg64 .x24 ∧
    sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧
    sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

/-- Actual short-list parsing updates the caller's slice past the entire
child, while retaining a private cursor over its payload. Items are opaque. -/
theorem nestedChild_shortList_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p out slice : BitVec 64)
    (hp : first.toNat = 192 + payload.length)
    (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 128#64) 128 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (payload ++ suffix)).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + 1#64) 1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  have hpos : 0 < payload.length := by cases payload <;> simp_all
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hnonzero : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by
    bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&&
        255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 payload.length := by bv_bits
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.truncate 32 (BitVec.ofNat 64 payload.length) ≠ 0#32 := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
    simp only [List.length_cons, List.length_append]; bv_arith
  unfold inputBytes nestedChildEntryRegs heapU8LoopLocals nestedChildSaved MallocngProcPreserved
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (wp_step; wp_steps))

end CaseStudies.AlloyRlp.Proofs
