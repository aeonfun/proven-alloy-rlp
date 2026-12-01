module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- A successful allocating u64-list prefix has a two-byte resource index,
regardless of the length or contents of the unused borrowed suffix. -/
theorem tierC_decode_size_word_suffix (suffix : List UInt8) :
    tierCDecodeSize (0xc1 :: 0x01 :: suffix) = 2 := by
  simp [tierCDecodeSize, decodeHeader, explicitHeader]

/-- The corresponding nonempty nested-list prefix has extent three. -/
theorem tierC_decode_size_nested_suffix (suffix : List UInt8) :
    tierCDecodeSize (0xc2 :: 0xc1 :: 0x01 :: suffix) = 3 := by
  simp [tierCDecodeSize, decodeHeader, explicitHeader]

theorem tierC_decode_word_suffix (suffix : List UInt8) :
    (decodeVecU64Result (0xc1 :: 0x01 :: suffix)).length = 1 := by
  simp [decodeVecU64Result, heapWordResult, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, decodeUIntItems, decodeUInt,
    Except.mapError, Except.bind, Bind.bind, bigEndian]

theorem tierC_decode_nested_suffix (suffix : List UInt8) :
    (decodeVecVecU8Result (0xc2 :: 0xc1 :: 0x01 :: suffix)).values.length = 1 := by
  simp [decodeVecVecU8Result, decodeVecVecU8, decodeVecU8Items, decodeVecU8,
    decodeUIntList, decodeBytesList, decodeBytes, decodeHeader, explicitHeader,
    decodeUIntItems, decodeUInt, Except.mapError, Except.bind, Bind.bind, Except.map, bigEndian]

theorem tierC_decode_append_suffix (suffix : List UInt8) :
    decodeAppendU64 [] (0xc1 :: 0x01 :: suffix) = ⟨[1], 2, 0⟩ := by
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, explicitHeader,
    appendUIntItems, decodeU64, decodeUInt, Except.mapError, Except.bind, Bind.bind, bigEndian]

end CaseStudies.AlloyRlp.Proofs
