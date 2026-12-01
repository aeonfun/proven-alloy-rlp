module

public import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources
public import CaseStudies.AlloyRlp.Proofs.TierCNestedEncodeResources

import CaseStudies.AlloyRlp.Proofs.TierCRawResources

public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
import CaseStudies.AlloyRlp.Proofs.TierCNestedDecodeResources
public import CaseStudies.AlloyRlp.Theorems.HeapUnconditional

/-! The priority certificates use the real `mallocngIface`, not the sealed
interface used by the historical boundary counterexample. The input `c1 01`
is a successful one-element list and thus exercises an allocating export. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Witnesses
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open NonVacuity Proofs.PremiseChecks
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

local instance (p : BitVec 64) (size align : Nat) : Decidable (tierCBorrowDomain p size align) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
local instance (p : BitVec 64) (values : List (List UInt8)) (ptrs : List (BitVec 64)) :
    Decidable (tierCNestedDomain p values ptrs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The no-OOM strengthening leaves the complete concrete precondition
unchanged, so the existing initialized-machine witness applies verbatim. -/
private theorem heapNoOom_witness {lib : MultiPlacedLib} {mpl : MultiPlacement}
    {name : String} {h : HeapContext} {args : CallMemory → List (Reg × BitVec 64)}
    {bytes initial : List UInt8} {width : Nat} {result : HeapResult} {m : CallMemory}
    (hw : CallWitness lib mpl name (heapCallSpec mpl h args bytes initial width result) m) :
    CallWitness lib mpl name (heapNoOomCallSpec mpl h args bytes initial width result) m := hw

private theorem heap_layout : ModelLayout alloyRlpHeapMultiLib allocatorHeapValidPlacement
    [0xc1, 0x01] (List.replicate 40 0) := by decide +kernel

private theorem tierC_layout : ModelLayout alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement
    [0xc1, 0x01] (List.replicate 40 0) := by decide +kernel

/-- The real Tier B precondition, full code loading, placement guard and the
universal allocator premise coexist. Instantiating the public theorem gives a
finite execution; the independent decoded result is the nonempty vector [1]. -/
theorem decodeVecU8_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName,
      CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u8"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ)
          (decoderArgs [0xc1, 0x01]) [0xc1, 0x01] (List.replicate 40 0) 1
          (decodeVecU8Result [0xc1, 0x01])) modelCall ∧
      decodeVecU8Result [0xc1, 0x01] = ⟨[1], 1, 2, 0⟩ := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_vec_u8" (decoderArgs [0xc1, 0x01])
    [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])
    heap_layout (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((decodeVecU8_correct : DecodeVecU8Correct) (modelContext γ)
    allocatorContract_of_placeable _ _), by decide +kernel⟩

/-- A distinct Tier C export has a simultaneously satisfiable full precondition
at the real interface, including its stronger physical/VA resource envelope. -/
theorem tierCDecodeVecU64_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName,
      CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_vec_u64"
        (tierCFreshSpec allocatorTierCValidPlacement (modelContext γ)
          [0xc1, 0x01] (List.replicate 40 0) (decodeVecU64Result [0xc1, 0x01])) modelCall ∧
      decodeVecU64Result [0xc1, 0x01] = ⟨wordLE 1, 1, 2, 0⟩ := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := tierCFreshWitness "rlp_decode_vec_u64" [0xc1, 0x01]
    (List.replicate 40 0) (decodeVecU64Result [0xc1, 0x01])
    tierC_layout (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, hw.exercise ((tierCDecodeVecU64_correct : TierCDecodeVecU64Correct) (modelContext γ)
    allocatorContract_of_tierC_placeable _ _), by decide +kernel⟩

theorem decodeBytes_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_bytes"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0x82, 0xaa, 0xbb])
          [0x82, 0xaa, 0xbb] (List.replicate 40 0) 1 (decodeBytesResult [0x82, 0xaa, 0xbb])) modelCall := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_bytes" (decoderArgs [0x82, 0xaa, 0xbb]) [0x82, 0xaa, 0xbb]
    (List.replicate 40 0) 1 (decodeBytesResult [0x82, 0xaa, 0xbb])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((decodeBytes_correct : DecodeBytesCorrect) (modelContext γ) allocatorContract_of_placeable [0x82, 0xaa, 0xbb] _)⟩

theorem decodeString_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_string"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0x82, 0x68, 0x69])
          [0x82, 0x68, 0x69] (List.replicate 40 0) 1 (decodeStringResult [0x82, 0x68, 0x69])) modelCall := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_string" (decoderArgs [0x82, 0x68, 0x69]) [0x82, 0x68, 0x69]
    (List.replicate 40 0) 1 (decodeStringResult [0x82, 0x68, 0x69])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((decodeString_correct : DecodeStringCorrect) (modelContext γ) allocatorContract_of_placeable [0x82, 0x68, 0x69] _)⟩

theorem decodeVecU64_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u64"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01])) modelCall := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_vec_u64" (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
    (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((decodeVecU64_correct : DecodeVecU64Correct) (modelContext γ) allocatorContract_of_placeable [0xc1, 0x01] _)⟩

theorem encodeBytesVec_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_encode_bytes_vec"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0xaa, 0xbb])
          [0xaa, 0xbb] (List.replicate 40 0) 1 (encodeBytesVecResult [0xaa, 0xbb])) modelCall := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_encode_bytes_vec" (decoderArgs [0xaa, 0xbb]) [0xaa, 0xbb]
    (List.replicate 40 0) 1 (encodeBytesVecResult [0xaa, 0xbb])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((encodeBytesVec_correct : EncodeBytesVecCorrect) (modelContext γ) allocatorContract_of_placeable [0xaa, 0xbb] _)⟩

theorem encodeU64Vec_correct_nonvacuous :
    (∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_encode_u64_vec"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (fun m => [(.x0, 128#64), (.x1, m.output)])
          [] (List.replicate 40 0) 1 (encodeU64VecResult 128)) modelCall := by
  refine ⟨allocatorContract_of_placeable, ?_⟩
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_encode_u64_vec" (fun m => [(.x0, 128#64), (.x1, m.output)]) []
    (List.replicate 40 0) 1 (encodeU64VecResult 128)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (heapNoOom_witness hw).exercise ((encodeU64Vec_correct : EncodeU64VecCorrect) (modelContext γ) allocatorContract_of_placeable 128#64 _)⟩

theorem headerDecodeRaw_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_header_decode_raw"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 2 56
          (decoderArgs [0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 (0 : UInt8)).length = 56)
          (fun m => inputBytes m.input [0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 56 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc1, 0x01] ∗
            tierCRawOutput (modelContext γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
          (decodeRawResult [0xc1, 0x01]).error
          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_header_decode_raw"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 2 56
          (decoderArgs [0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 (0 : UInt8)).length = 56)
          (fun m => inputBytes m.input [0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 56 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc1, 0x01] ∗
            tierCRawOutput (modelContext γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
          (decodeRawResult [0xc1, 0x01]).error
          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])) modelCall := by
    apply tierCCallWitness_resources
      (resources := fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])
      (bytes := ([0xc1, 0x01])) (initial := (List.replicate 56 (0 : UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, inputBytes,
        modelContext]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Or.inr (Proofs.tierCRawResourcesFit_of_heap _ 2 _ s (Proofs.raw_spans_length_le [0xc1, 0x01]) hf)
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((headerDecodeRaw_correct : HeaderDecodeRawCorrect) (modelContext γ) allocatorContract_of_tierC_placeable [0xc1, 0x01] _)⟩

theorem decodeVecVecU8_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_vec_vec_u8"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 3 40
          (decoderArgs [0xc2, 0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
          (fun m => inputBytes m.input [0xc2, 0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc2, 0xc1, 0x01] ∗
            tierCNestedOutput (modelContext γ) 3 m.output (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
          (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
          (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01])) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_vec_vec_u8"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 3 40
          (decoderArgs [0xc2, 0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
          (fun m => inputBytes m.input [0xc2, 0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc2, 0xc1, 0x01] ∗
            tierCNestedOutput (modelContext γ) 3 m.output (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
          (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
          (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01])) modelCall := by
    apply tierCCallWitness_resources (bytes := ([0xc2, 0xc1, 0x01])) (initial := (List.replicate 40 (0 : UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, inputBytes,
        modelContext]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Or.inr (Proofs.tierCNestedDecodeResourcesFit_of_heap _ 3 s hf)
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((decodeVecVecU8_correct : DecodeVecVecU8Correct) (modelContext γ) allocatorContract_of_tierC_placeable [0xc2, 0xc1, 0x01] _)⟩

theorem encodeVecU64_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] (List.replicate 40 0) false) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] (List.replicate 40 0) false) modelCall := by
    unfold tierCEncodeWordsSpec
    apply tierCCallWitness_resources
      (resources := fun h _ => TierCFundingResourcesFit h (tierCWordEncodeFundingProfile 1)) (bytes := (wordLE 1)) (initial := (List.replicate 40 (0 : UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, inputBytes,
        modelContext]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Proofs.tierCWordEncodeFundingResourcesFit_of_heap _ 1 s hf
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((encodeVecU64_correct : EncodeVecU64Correct) (modelContext γ) allocatorContract_of_tierC_placeable [1#64] _)⟩

theorem lengthVecU64_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] [] true) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] [] true) modelCall := by
    unfold tierCEncodeWordsSpec
    apply tierCCallWitness_resources
      (resources := fun h _ => TierCRawResourcesFit h 1) (bytes := (wordLE 1)) (initial := (([] : List UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, inputBytes,
        modelContext]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Proofs.tierCRawResourcesFit_of_heap _ 8 1 s (by decide) hf
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((lengthVecU64_correct : LengthVecU64Correct) (modelContext γ) allocatorContract_of_tierC_placeable [1#64])⟩

theorem encodeVecVecU8_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] (List.replicate 40 0) false) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] (List.replicate 40 0) false) modelCall := by
    unfold tierCEncodeNestedSpec
    apply tierCCallWitness_resources (bytes := (tierCNestedInputRecord [[]] [0x3003000#64])) (initial := (List.replicate 40 (0 : UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, tierCNestedInput, tierCNestedInputRecord, inputBytes,
        sepAll]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Proofs.tierCNestedEncodeFundingResourcesFit_of_heap _ _ s hf
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((encodeVecVecU8_correct : EncodeVecVecU8Correct) (modelContext γ) allocatorContract_of_tierC_placeable [[]] [0x3003000#64] _)⟩

theorem lengthVecVecU8_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] [] true) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] [] true) modelCall := by
    unfold tierCEncodeNestedSpec
    apply tierCCallWitness_resources (bytes := (tierCNestedInputRecord [[]] [0x3003000#64])) (initial := (([] : List UInt8)))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, tierCNestedInput, tierCNestedInputRecord, inputBytes,
        sepAll]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
    · intro γ s hf
      exact Proofs.tierCNestedEncodeFundingResourcesFit_of_heap _ _ s hf
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((lengthVecVecU8_correct : LengthVecVecU8Correct) (modelContext γ) allocatorContract_of_tierC_placeable [[]] [0x3003000#64])⟩

theorem decodeAppendU64_correct_nonvacuous :
    (∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_append_u64"
        (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ) [0xc1, 0x01] [] 8#64 0 0#64 0#64) modelCall := by
  refine ⟨allocatorContract_of_tierC_placeable, ?_⟩
  have hw : ∃ γ : GhostName, CallWitness alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_append_u64"
        (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ) [0xc1, 0x01] [] 8#64 0 0#64 0#64) modelCall := by
    unfold tierCAppendSpec
    dsimp only [modelContext]
    apply tierCCallWitness_resources (bytes := ([0xc1, 0x01])) (initial := (appendRecord 8 0 ⟨[], 0, 0⟩))
      (hresources := by intro γ s hf; exact Or.inr (Proofs.tierCU64DecodeFundingResourcesFit_of_heap _ _ s hf))
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro _; decide +kernel
    · intro γ
      simp [callerData, inputBytes,
        tierCOwnedVec, tierCVecStorage]
      try apply Entails.pure_right (by decide +kernel)
      sep_frame
  obtain ⟨γ, hw⟩ := hw
  exact ⟨γ, hw.exercise ((decodeAppendU64_correct : DecodeAppendU64Correct) (modelContext γ) allocatorContract_of_tierC_placeable [0xc1, 0x01] [] 8#64 0 0#64 0#64)⟩

theorem decodeVecU8_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u8"
      (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01] (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])) modelCall := by
  obtain ⟨γ, hw, _⟩ := decodeVecU8_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeVecU8_correct_unconditional : DecodeVecU8CorrectUnconditional) (modelContext γ) [0xc1, 0x01] _)⟩

theorem tierCDecodeVecU64_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_vec_u64"
      (tierCFreshSpec allocatorTierCValidPlacement (modelContext γ) [0xc1, 0x01] (List.replicate 40 0) (decodeVecU64Result [0xc1, 0x01])) modelCall := by
  obtain ⟨γ, hw, _⟩ := tierCDecodeVecU64_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((tierCDecodeVecU64_correct_unconditional : TierCDecodeVecU64CorrectUnconditional) (modelContext γ) [0xc1, 0x01] _)⟩

theorem decodeBytes_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_bytes"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0x82, 0xaa, 0xbb])
          [0x82, 0xaa, 0xbb] (List.replicate 40 0) 1 (decodeBytesResult [0x82, 0xaa, 0xbb])) modelCall := by
  obtain ⟨γ, hw⟩ := decodeBytes_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeBytes_correct_unconditional : DecodeBytesCorrectUnconditional) (modelContext γ) [0x82, 0xaa, 0xbb] _)⟩

theorem decodeString_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_string"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0x82, 0x68, 0x69])
          [0x82, 0x68, 0x69] (List.replicate 40 0) 1 (decodeStringResult [0x82, 0x68, 0x69])) modelCall := by
  obtain ⟨γ, hw⟩ := decodeString_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeString_correct_unconditional : DecodeStringCorrectUnconditional) (modelContext γ) [0x82, 0x68, 0x69] _)⟩

theorem decodeVecU64_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u64"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0xc1, 0x01])
          [0xc1, 0x01] (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01])) modelCall := by
  obtain ⟨γ, hw⟩ := decodeVecU64_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeVecU64_correct_unconditional : DecodeVecU64CorrectUnconditional) (modelContext γ) [0xc1, 0x01] _)⟩

theorem encodeBytesVec_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_encode_bytes_vec"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs [0xaa, 0xbb])
          [0xaa, 0xbb] (List.replicate 40 0) 1 (encodeBytesVecResult [0xaa, 0xbb])) modelCall := by
  obtain ⟨γ, hw⟩ := encodeBytesVec_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((encodeBytesVec_correct_unconditional : EncodeBytesVecCorrectUnconditional) (modelContext γ) [0xaa, 0xbb] _)⟩

theorem encodeU64Vec_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_encode_u64_vec"
        (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (fun m => [(.x0, 128#64), (.x1, m.output)])
          [] (List.replicate 40 0) 1 (encodeU64VecResult 128)) modelCall := by
  obtain ⟨γ, hw⟩ := encodeU64Vec_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((encodeU64Vec_correct_unconditional : EncodeU64VecCorrectUnconditional) (modelContext γ) 128#64 _)⟩

theorem headerDecodeRaw_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_header_decode_raw"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 2 56
          (decoderArgs [0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 (0 : UInt8)).length = 56)
          (fun m => inputBytes m.input [0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 56 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc1, 0x01] ∗
            tierCRawOutput (modelContext γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
          (decodeRawResult [0xc1, 0x01]).error
          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])) modelCall := by
  obtain ⟨γ, hw⟩ := headerDecodeRaw_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((headerDecodeRaw_correct_unconditional : HeaderDecodeRawCorrectUnconditional) (modelContext γ) [0xc1, 0x01] _)⟩

theorem decodeVecVecU8_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_vec_vec_u8"
        (tierCHeapCallSpec allocatorTierCValidPlacement (modelContext γ) 3 40
          (decoderArgs [0xc2, 0xc1, 0x01])
          (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
          (fun m => inputBytes m.input [0xc2, 0xc1, 0x01] ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
          (fun m budget => inputBytes m.input [0xc2, 0xc1, 0x01] ∗
            tierCNestedOutput (modelContext γ) 3 m.output (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
          (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
          (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01])) modelCall := by
  obtain ⟨γ, hw⟩ := decodeVecVecU8_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeVecVecU8_correct_unconditional : DecodeVecVecU8CorrectUnconditional) (modelContext γ) [0xc2, 0xc1, 0x01] _)⟩

theorem encodeVecU64_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] (List.replicate 40 0) false) modelCall := by
  obtain ⟨γ, hw⟩ := encodeVecU64_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((encodeVecU64_correct_unconditional : EncodeVecU64CorrectUnconditional) (modelContext γ) [1#64] _)⟩

theorem lengthVecU64_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_u64"
        (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) [1#64] [] true) modelCall := by
  obtain ⟨γ, hw⟩ := lengthVecU64_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((lengthVecU64_correct_unconditional : LengthVecU64CorrectUnconditional) (modelContext γ) [1#64])⟩

theorem encodeVecVecU8_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_encode_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] (List.replicate 40 0) false) modelCall := by
  obtain ⟨γ, hw⟩ := encodeVecVecU8_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((encodeVecVecU8_correct_unconditional : EncodeVecVecU8CorrectUnconditional) (modelContext γ) [[]] [0x3003000#64] _)⟩

theorem lengthVecVecU8_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_length_vec_vec_u8"
        (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ) [[]] [0x3003000#64] [] true) modelCall := by
  obtain ⟨γ, hw⟩ := lengthVecVecU8_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((lengthVecVecU8_correct_unconditional : LengthVecVecU8CorrectUnconditional) (modelContext γ) [[]] [0x3003000#64])⟩

theorem decodeAppendU64_correct_unconditional_nonvacuous :
    ∃ γ : GhostName, CallExercised alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement "rlp_decode_append_u64"
        (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ) [0xc1, 0x01] [] 8#64 0 0#64 0#64) modelCall := by
  obtain ⟨γ, hw⟩ := decodeAppendU64_correct_nonvacuous.2
  exact ⟨γ, hw.witness.exercise ((decodeAppendU64_correct_unconditional : DecodeAppendU64CorrectUnconditional) (modelContext γ) [0xc1, 0x01] [] 8#64 0 0#64 0#64)⟩

end CaseStudies.AlloyRlp.Witnesses
