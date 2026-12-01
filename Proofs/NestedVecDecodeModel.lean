module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Each successful child costs a list header and at least one wire byte per
decoded integer. Empty children still consume their canonical list header. -/
theorem nestedVec_child_size (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed)) : 1 + values.length ≤ consumed := by
  obtain ⟨header, off, hh, hl, hused, hi⟩ := nestedChild_decode_success_cases bytes values consumed ho
  have hbound := decodeHeader_bounds bytes header off hh
  have hpay : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  have hwire := heap_u8_items_canonical ((bytes.drop off).take header.payloadLength) values hi
  have hw := congrArg List.length hwire
  have hv := (heapU8WireList_length values).1
  rw [hpay] at hw
  have hoff : 0 < off := by
    by_cases hz : header.payloadLength = 0
    · obtain ⟨suffix, _, he⟩ := nestedChild_empty_header_shape bytes header off hh hl hz
      omega
    · have hs := heapU8ListHeaderShape_of_decode bytes header off hh hl (by omega)
      have hpos : ∀ {bs : List UInt8} {size k : Nat}, HeapU8ListHeaderShape bs size k → 0 < k := by
        intro bs size k hs
        cases hs <;> omega
      exact hpos hs
  omega

/-- Global decoded-child and integer counts are bounded by the actual wire
payload. This supplies internal growth and budget guards for every input. -/
theorem nestedVec_items_size (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (ho : decodeVecU8Items fuel bytes = .ok values) :
    values.length + (values.map List.length).sum ≤ bytes.length := by
  induction fuel generalizing bytes values with
  | zero =>
    cases bytes with
    | nil => simp only [decodeVecU8Items, Except.ok.injEq] at ho; subst values; simp
    | cons first tail => simp [decodeVecU8Items] at ho
  | succ fuel ih =>
    by_cases hz : bytes = []
    · subst bytes
      simp only [decodeVecU8Items, Except.ok.injEq] at ho
      subst values
      simp
    · obtain ⟨value, consumed, rest, hc, hr, rfl⟩ := nestedVec_items_cons fuel bytes values hz ho
      have hs := nestedVec_child_size bytes value consumed hc
      have hp := nestedVec_child_progress bytes value consumed hc
      have ht := ih (bytes.drop consumed) rest hr
      simp only [List.length_drop] at ht
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem nestedVec_items_empty (fuel : Nat) (bytes : List UInt8)
    (ho : decodeVecU8Items fuel bytes = .ok []) : bytes = [] := by
  by_cases hz : bytes = []
  · exact hz
  · cases fuel with
    | zero => cases bytes <;> simp_all [decodeVecU8Items]
    | succ fuel =>
      obtain ⟨_, _, _, _, _, he⟩ := nestedVec_items_cons fuel bytes [] hz ho
      contradiction

end CaseStudies.AlloyRlp.Proofs
