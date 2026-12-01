module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongOne
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongTwo
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongThree
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongFour
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongFive
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongSix
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongSeven
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongEight

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All eight actual canonical long length fields, with arbitrary child bytes. -/
theorem pure_tierCVecU64_append_long_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (cursor p vec : BitVec 64)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8) (hp : first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hs : payload.length = bigEndian field) (hl : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    TierCU64AppendLongEntry s0 first field payload suffix cursor p vec := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hw
  · exact pure_tierCVecU64_append_long_one_enter s0 first d0 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_two_enter s0 first d0 d1 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_three_enter s0 first d0 d1 d2 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_four_enter s0 first d0 d1 d2 d3 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_five_enter s0 first d0 d1 d2 d3 d4 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_six_enter s0 first d0 d1 d2 d3 d4 d5 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · exact pure_tierCVecU64_append_long_seven_enter s0 first d0 d1 d2 d3 d4 d5 d6 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hw
      omega
    subst tail
    exact pure_tierCVecU64_append_long_eight_enter s0 first d0 d1 d2 d3 d4 d5 d6 d7 payload suffix cursor p vec
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx1 hx2

/-- The shared original-entry contract for any canonical nonempty header. -/
def TierCU64AppendHeaderEntry [RlpTierCHeapPlaced] (s0 : State) (bytes : List UInt8)
    (cursor p vec : BitVec 64) (off size suffix : Nat) : Prop :=
  SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 340#64) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 size ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + size))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix) ∗
          ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 off)) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 size) ∗
          memRegion (s0.sp - 112#64) 8 ∗ memRegion (s0.sp - 88#64) 24 ∗
          tierCU64AppendSaved (s0.sp - 112#64) s0))

/-- Every canonical nonempty list header reaches the actual scalar loop.
The wire decomposition follows from the reviewed header decoder alone. -/
theorem pure_tierCVecU64_append_list_enter [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (cursor p vec : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    TierCU64AppendHeaderEntry s0 bytes cursor p vec off header.payloadLength
      (bytes.length - off - header.payloadLength) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | short first payload suffix hp hne hs =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact pure_tierCVecU64_append_short_enter s0 first payload suffix cursor p vec hp hne hs hb hpc hrun hsp hx1 hx2
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length - (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact pure_tierCVecU64_append_long_enter s0 first field payload suffix cursor p vec hw hp hz hs hlarge hb hpc hrun hsp hx1 hx2

/-- Lift the verified allocation-free parser to standard syscall semantics,
retaining exact VM preservation for the later allocator-environment composition. -/
theorem tierCVecU64_append_list_enter [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (cursor p vec : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 340#64) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp - 112#64) 112)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
          sf.readReg64 .x8 = BitVec.ofNat 64 header.payloadLength ∧
          sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x2 = vec ∧
          sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
          sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
          sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
          sf.readReg64 .x28 = s0.readReg64 .x28 ∧
          calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
          (inputBytes p bytes ∗
            (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
            ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
            ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 off)) ∗
            ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 header.payloadLength) ∗
            memRegion (s0.sp - 112#64) 8 ∗ memRegion (s0.sp - 88#64) 24 ∗
            tierCU64AppendSaved (s0.sp - 112#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_list_enter s0 bytes header off cursor p vec ho hl hn hb
    hpc hrun hsp hx1 hx2

end CaseStudies.AlloyRlp.Proofs
