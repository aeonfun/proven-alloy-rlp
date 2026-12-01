module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Decoder frame words actually saved by block 9, including the unused gap. -/
def heapBytesSavedRegs (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 64#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 72#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x23) ∗ memRegion (sp + 88#64) 8 ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x19)

/-- Registers immediately before the allocator marker, not a successful
allocation assumption. The decoded payload pointer/length are exact. -/
def heapBytesEntryRegs (entry sf : State) (out cursor : BitVec 64)
    (total payload suffix : Nat) : Prop :=
  sf.sp = entry.sp - 128#64 ∧ sf.readReg64 .fp = entry.sp - 64#64 ∧
    sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 payload ∧
    sf.readReg64 .x21 = cursor ∧ sf.readReg64 .x22 = BitVec.ofNat 64 suffix ∧
    sf.readReg64 .x23 = BitVec.ofNat 64 total ∧
    sf.readReg64 .x24 = entry.readReg64 .x24 ∧
    sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧
    sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

/-- Literal byte strings enter the real allocation path with a one-byte request. -/
theorem heapBytes_literal_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (hp : first.toNat < 128) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: tail).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapBytesEntryRegs s0 sf out p (first :: tail).length 1 tail.length)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 64 ∗
          heapBytesSavedRegs (s0.sp - 128#64) s0)) := by
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrem : BitVec.ofNat 64 (first :: tail).length - 1#64 = BitVec.ofNat 64 tail.length := by
    simp only [List.length_cons]; bv_lin
  unfold inputBytes heapBytesEntryRegs heapBytesSavedRegs MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (wp_step; wp_steps))

/-- Lift the entire nonallocating literal prefix to the real standard-handler
program, deriving unchanged permissions, brk and physical availability. -/
theorem heapBytes_literal_enter_preserved [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (hp : first.toNat < 128) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: tail).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => heapBytesEntryRegs s0 sf out p (first :: tail).length 1 tail.length)
          (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 64 ∗
            heapBytesSavedRegs (s0.sp - 128#64) s0) sf Q) := by
  exact SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapBytes_literal_enter s0 first tail p out hp hb hpc hrun hsp hx0 hx1 hx2)

/-- Non-singleton short strings retain arbitrary binary payloads and suffixes,
and reach the actual allocation marker with the exact payload length. -/
theorem heapBytes_short_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hp : first.toNat = 128 + payload.length)
    (hn : payload ≠ []) (hs : payload.length ≤ 55) (hne : payload.length ≠ 1)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (payload ++ suffix)).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapBytesEntryRegs s0 sf out (p + 1#64)
        (first :: (payload ++ suffix)).length payload.length suffix.length)
        (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 128#64) 64 ∗
          heapBytesSavedRegs (s0.sp - 128#64) s0)) := by
  have hpos : 0 < payload.length := by
    cases payload with
    | nil => exact False.elim (hn rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hsize : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 = BitVec.ofNat 64 payload.length := by bv_bits
  have hnotone : BitVec.truncate 32 (BitVec.ofNat 64 payload.length) ≠ 1#32 := by bv_arith
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hnonzero : BitVec.truncate 32 (BitVec.ofNat 64 payload.length) ≠ 0#32 := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
    simp only [List.length_cons, List.length_append]; bv_lin
  have hcmp64 : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
  have hsign8 : first.toBitVec.getLsbD 7 = true := by bv_bits
  have hone64 : BitVec.truncate 32 (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) ≠ 1#32 := by
    rw [hsize]; exact hnotone
  have hnonzero64 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 ≠ 0#64 := by
    rw [hsize]; bv_arith
  unfold inputBytes heapBytesEntryRegs heapBytesSavedRegs MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_step
  wp_steps
  wp_step
  wp_steps
  wp_step
  wp_steps
  wp_step
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  constructor
  · simp only [wp_norm, arm64_norm]
    repeat' constructor
  · simp only [wp_norm, arm64_norm]
    sep_entail

/-- A high singleton is a canonical explicit short string, including bytes
that would be invalid UTF-8. It requests exactly one byte. -/
theorem heapBytes_singleton_enter [RlpHeapPlaced] (s0 : State)
    (value : UInt8) (suffix : List UInt8) (p out : BitVec 64)
    (hp : 128 ≤ value.toNat) (hb : (129 :: value :: suffix).length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (129 :: value :: suffix).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p (129 :: value :: suffix) ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapBytesEntryRegs s0 sf out (p + 1#64)
        (129 :: value :: suffix).length 1 suffix.length)
        (inputBytes p (129 :: value :: suffix) ∗ memRegion (s0.sp - 128#64) 64 ∗
          heapBytesSavedRegs (s0.sp - 128#64) s0)) := by
  have hu : value.toNat < 256 := value.toBitVec.isLt
  have hv : value.toBitVec.toNat = value.toNat := rfl
  have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: value :: suffix).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hnonzero : BitVec.ofNat 64 (129 :: value :: suffix).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrem : BitVec.ofNat 64 (129 :: value :: suffix).length - 1#64 - 1#64 =
      BitVec.ofNat 64 suffix.length := by simp only [List.length_cons]; bv_lin
  unfold inputBytes heapBytesEntryRegs heapBytesSavedRegs MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (wp_step; wp_steps))

end CaseStudies.AlloyRlp.Proofs
