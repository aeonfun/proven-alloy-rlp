module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesHeaderShape
public import CaseStudies.AlloyRlp.Proofs.HeapBytesLongEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Every successful nonempty string header reaches the real allocation marker.
The decomposition is proved from the reviewed specification; it is not assumed. -/
theorem heapBytes_nonempty_pure_enter [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = false) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapBytesEntryRegs s0 sf out (p + BitVec.ofNat 64 off) bytes.length
        header.payloadLength (bytes.length - off - header.payloadLength))
        (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 64 ∗
          heapBytesSavedRegs (s0.sp - 128#64) s0)) := by
  have hshape := heapBytesHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | literal first tail hp =>
    simpa only [BitVec.add_zero, Nat.sub_zero,
      List.length_cons, Nat.add_sub_cancel] using
      heapBytes_literal_enter s0 first tail p out hp hb hpc hrun hsp hx0 hx1 hx2
  | single value suffix hp =>
    have hrem : (129 :: value :: suffix).length - 1 - 1 = suffix.length := by simp
    rw [hrem]
    exact heapBytes_singleton_enter s0 value suffix p out hp hb hpc hrun hsp hx0 hx1 hx2
  | short first payload suffix hp hne hs hnotone =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact heapBytes_short_enter s0 first payload suffix p out hp hne hs hnotone hb
      hpc hrun hsp hx0 hx1 hx2
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length -
        (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact heapBytes_long_enter s0 first field payload suffix p out hw hp hz hs hlarge hb
      hpc hrun hsp hx0 hx1 hx2

/-- The actual standard-handler header prefix, preserving every VM resource
needed to index the reviewed allocator environment at the malloc cutpoint. -/
theorem heapBytes_nonempty_enter [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = false) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => heapBytesEntryRegs s0 sf out (p + BitVec.ofNat 64 off) bytes.length
          header.payloadLength (bytes.length - off - header.payloadLength))
          (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 64 ∗
            heapBytesSavedRegs (s0.sp - 128#64) s0) sf Q) := by
  exact SepWP.lift_noSyscalls
    (prog := heapPC9.rebase heapPl9.base (fun _ => none))
    (by intro pc; exact Arm64.Obj.PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapBytes_nonempty_pure_enter s0 bytes header off p out ho hl hn hb hpc hrun hsp hx0 hx1 hx2)

end CaseStudies.AlloyRlp.Proofs
