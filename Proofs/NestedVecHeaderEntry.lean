module

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderLoop
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryOne
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryTwo
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryThree
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryFour
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryFive
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntrySix
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntrySeven
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryEight

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All eight actual canonical long length fields, with arbitrary child bytes. -/
theorem pure_nestedVec_longList_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out : BitVec 64)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8) (hp : first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hs : payload.length = bigEndian field) (hl : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    nestedVecLongEntryGoal s0 first field payload suffix p out := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hw
  · exact pure_nestedVec_longList_one_enter s0 first d0 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_two_enter s0 first d0 d1 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_three_enter s0 first d0 d1 d2 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_four_enter s0 first d0 d1 d2 d3 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_five_enter s0 first d0 d1 d2 d3 d4 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_six_enter s0 first d0 d1 d2 d3 d4 d5 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · exact pure_nestedVec_longList_seven_enter s0 first d0 d1 d2 d3 d4 d5 d6 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hw
      omega
    subst tail
    exact pure_nestedVec_longList_eight_enter s0 first d0 d1 d2 d3 d4 d5 d6 d7 payload suffix p out
      (by simpa using hp) (by simpa using hz) hs hl hb hpc hrun hsp hx0 hx1 hx2

/-- Original outer entry for every canonical nonempty list, derived only from
the independently reviewed header decoder. Child decoding is not assumed. -/
theorem pure_nestedVec_list_enter [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length) (hx2 : s0.readReg64 .x2 = out) :
    NestedVecHeaderEntry s0 bytes p out off header.payloadLength (bytes.length - off - header.payloadLength) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | short first payload suffix hp hne hs =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact pure_nestedVec_shortList_enter s0 first payload suffix p out hp hne hs hb hpc hrun hsp hx0 hx1 hx2
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length - (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact pure_nestedVec_longList_enter s0 first field payload suffix p out hw hp hz hs hlarge hb hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
