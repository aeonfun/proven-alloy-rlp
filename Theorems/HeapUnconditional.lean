module

public import CaseStudies.AlloyRlp.Theorems.AllocatorContractProved
public import CaseStudies.AlloyRlp.Theorems.HeapEncodeU64
public import CaseStudies.AlloyRlp.Theorems.HeaderRaw
public import CaseStudies.AlloyRlp.Theorems.TierCHeapVecU64
public import CaseStudies.AlloyRlp.Theorems.HeapAppend
public import CaseStudies.AlloyRlp.Theorems.HeapVecU64Encode
public import CaseStudies.AlloyRlp.Theorems.HeapString
public import CaseStudies.AlloyRlp.Theorems.HeapVecVecU8Encode
public import CaseStudies.AlloyRlp.Theorems.HeapVecU8
public import CaseStudies.AlloyRlp.Theorems.HeapVecU64
public import CaseStudies.AlloyRlp.Theorems.HeapVecU64Length
public import CaseStudies.AlloyRlp.Theorems.HeapBytes
public import CaseStudies.AlloyRlp.Theorems.HeapVecVecU8Length
public import CaseStudies.AlloyRlp.Theorems.HeapVecVecU8
public import CaseStudies.AlloyRlp.Theorems.HeapBytesEncode

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem encodeU64Vec_correct_unconditional : EncodeU64VecCorrectUnconditional := by
  intro ctx value initial
  exact encodeU64Vec_correct ctx allocatorContract_of_placeable value initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem headerDecodeRaw_correct_unconditional : HeaderDecodeRawCorrectUnconditional := by
  intro ctx bytes initial
  exact headerDecodeRaw_correct ctx allocatorContract_of_tierC_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem tierCDecodeVecU64_correct_unconditional : TierCDecodeVecU64CorrectUnconditional := by
  intro ctx bytes initial
  exact tierCDecodeVecU64_correct ctx allocatorContract_of_tierC_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeAppendU64_correct_unconditional : DecodeAppendU64CorrectUnconditional := by
  intro ctx bytes old data capacity oldConsumed oldError
  exact decodeAppendU64_correct ctx allocatorContract_of_tierC_placeable bytes old data capacity oldConsumed oldError

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem encodeVecU64_correct_unconditional : EncodeVecU64CorrectUnconditional := by
  intro ctx values initial
  exact encodeVecU64_correct ctx allocatorContract_of_tierC_placeable values initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeString_correct_unconditional : DecodeStringCorrectUnconditional := by
  intro ctx bytes initial
  exact decodeString_correct ctx allocatorContract_of_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem encodeVecVecU8_correct_unconditional : EncodeVecVecU8CorrectUnconditional := by
  intro ctx values ptrs initial
  exact encodeVecVecU8_correct ctx allocatorContract_of_tierC_placeable values ptrs initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeVecU8_correct_unconditional : DecodeVecU8CorrectUnconditional := by
  intro ctx bytes initial
  exact decodeVecU8_correct ctx allocatorContract_of_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeVecU64_correct_unconditional : DecodeVecU64CorrectUnconditional := by
  intro ctx bytes initial
  exact decodeVecU64_correct ctx allocatorContract_of_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem lengthVecU64_correct_unconditional : LengthVecU64CorrectUnconditional := by
  intro ctx values
  exact lengthVecU64_correct ctx allocatorContract_of_tierC_placeable values

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeBytes_correct_unconditional : DecodeBytesCorrectUnconditional := by
  intro ctx bytes initial
  exact decodeBytes_correct ctx allocatorContract_of_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem lengthVecVecU8_correct_unconditional : LengthVecVecU8CorrectUnconditional := by
  intro ctx values ptrs
  exact lengthVecVecU8_correct ctx allocatorContract_of_tierC_placeable values ptrs

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem decodeVecVecU8_correct_unconditional : DecodeVecVecU8CorrectUnconditional := by
  intro ctx bytes initial
  exact decodeVecVecU8_correct ctx allocatorContract_of_tierC_placeable bytes initial

/-- The reviewed heap contract with the allocator premise discharged. -/
theorem encodeBytesVec_correct_unconditional : EncodeBytesVecCorrectUnconditional := by
  intro ctx bytes initial
  exact encodeBytesVec_correct ctx allocatorContract_of_placeable bytes initial

end CaseStudies.AlloyRlp
