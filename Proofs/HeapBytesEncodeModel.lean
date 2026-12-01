module

public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem heapBytesEncode_length_ge (bytes : List UInt8) :
    bytes.length ≤ (encodeBytes bytes).length := by
  by_cases hn : bytes.length = 1
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    simp [encodeBytes]; split <;> simp
  · rw [encodeBytes_not_one bytes hn, List.length_append]
    omega

/-- The exact allocation request is the independently specified wire length. -/
theorem heapBytesEncode_length_pos (bytes : List UInt8) : 0 < (encodeBytes bytes).length := by
  cases bytes with
  | nil => decide
  | cons first tail =>
    cases tail with
    | nil => simp [encodeBytes]; split <;> simp
    | cons second tail =>
      rw [encodeBytes_not_one _ (by simp)]
      simp only [List.length_append, List.length_cons]
      omega

theorem heapBytesEncode_length_bound (bytes : List UInt8) (hb : bytes.length < 2^64) :
    (encodeBytes bytes).length ≤ bytes.length + 9 := by
  by_cases hn : bytes.length = 1
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    simp [encodeBytes]; split <;> simp
  · rw [encodeBytes_not_one bytes hn, List.length_append]
    change headerLength ⟨false, bytes.length⟩ + bytes.length ≤ bytes.length + 9
    by_cases hs : bytes.length < 56
    · rw [headerLength_short false bytes.length hs]; omega
    · have hlog : bytes.length.log2 < 64 := (Nat.log2_lt (by omega)).2 hb
      rw [headerLength_long false bytes.length (by omega)]
      omega

/-- All size and signed-capacity guards follow from the reviewed resource
domain; the theorem does not restrict the input bytes. -/
theorem heapBytesEncode_request (h : HeapContext) (bytes : List UInt8) (s : State)
    (hf : HeapResourcesFit h bytes.length s) :
    0 < (encodeBytes bytes).length ∧
      (encodeBytes bytes).length ≤ heapMaxRequest bytes.length ∧
      (encodeBytes bytes).length < 2^63 := by
  have hn := heap_resource_input_bound h bytes.length s hf
  have hb := heapBytesEncode_length_bound bytes (by omega)
  refine ⟨heapBytesEncode_length_pos bytes, ?_, ?_⟩
  · unfold heapMaxRequest; omega
  · omega

end CaseStudies.AlloyRlp.Proofs
