module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry1
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry2
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry3
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry4
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry5
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry6
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry7
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All eight canonical long-list widths establish the exact same payload
loop frame as a short list. Payload bytes and the outside suffix remain
arbitrary, and the owned input vector remains framed throughout. -/
theorem appendCore_longList_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p cursor out vec : BitVec 64)
    (hwidth : 1 ≤ field.length ∧ field.length ≤ 8)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 340#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x0 = out ∧ sf.readReg64 .x1 = cursor ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          memRegion (s0.sp - 112#64) 8 ∗
          ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length))) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
          memRegion (s0.sp - 88#64) 24 ∗ appendCoreSaved (s0.sp - 112#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hwidth
  · exact appendCore_longList_1_enter s0 first d0 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_2_enter s0 first d0 d1 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_3_enter s0 first d0 d1 d2 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_4_enter s0 first d0 d1 d2 d3 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_5_enter s0 first d0 d1 d2 d3 d4 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_6_enter s0 first d0 d1 d2 d3 d4 d5 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · exact appendCore_longList_7_enter s0 first d0 d1 d2 d3 d4 d5 d6 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst tail
    exact appendCore_longList_8_enter s0 first d0 d1 d2 d3 d4 d5 d6 d7 payload suffix p cursor out vec
      (by simpa using hprefix) hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
