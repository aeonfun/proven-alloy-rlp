module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderFail
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeWrapperError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- The original header-only machine ordinals agree with the reviewed model,
including truncation precedence and the Besu singleton canonicality case. -/
theorem tierCU64_header_empty_model :
    decodeVecU64Result [] = { error := heapU8ErrorCode 2 } := by decide

theorem tierCU64_header_literal_model (first : UInt8) (tail : List UInt8)
    (hf : first.toNat < 128) :
    decodeVecU64Result (first :: tail) = { error := heapU8ErrorCode 6 } := by
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hf, Except.mapError, Except.bind, Bind.bind,
    heapWordResult, heapU8ErrorCode, DecodeError.code]

theorem tierCU64_header_short_string_model (first : UInt8) (tail : List UInt8)
    (hf : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (h81 : first.toNat ≠ 129) :
    decodeVecU64Result (first :: tail) =
      { error := heapU8ErrorCode (if tail.length < first.toNat - 128 then 2 else 6) } := by
  have hnot : ¬first.toNat < 128 := by omega
  have hsingle : first.toNat - 128 ≠ 1 := by omega
  by_cases ht : tail.length < first.toNat - 128
  · have hfull : ¬1 + (first.toNat - 128) ≤ tail.length + 1 := by
      omega
    simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, hnot, hf.2, hsingle, explicitHeader, hfull,
      Except.mapError, Except.bind, Bind.bind, heapWordResult, heapU8ErrorCode, ht, DecodeError.code, RlpError.code]
  · have hfull : 1 + (first.toNat - 128) ≤ tail.length + 1 := by
      omega
    simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, hnot, hf.2, hsingle, explicitHeader, hfull,
      Except.mapError, Except.bind, Bind.bind, heapWordResult, heapU8ErrorCode, ht, DecodeError.code]

theorem tierCU64_header_81_empty_model :
    decodeVecU64Result [129] = { error := heapU8ErrorCode 2 } := by decide

theorem tierCU64_header_81_model (second : UInt8) (rest : List UInt8) :
    decodeVecU64Result (129 :: second :: rest) =
      { error := heapU8ErrorCode (if second.toNat < 128 then 3 else 6) } := by
  by_cases ht : second.toNat < 128
  all_goals
    simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, explicitHeader, ht, Except.mapError, Except.bind,
      Bind.bind, heapWordResult, heapU8ErrorCode, DecodeError.code, RlpError.code]

theorem tierCU64_header_short_list_truncated_model (first : UInt8) (tail : List UInt8)
    (hf : 192 ≤ first.toNat ∧ first.toNat ≤ 247) (ht : tail.length < first.toNat - 192) :
    decodeVecU64Result (first :: tail) = { error := heapU8ErrorCode 2 } := by
  have h1 : ¬first.toNat < 128 := by omega
  have h2 : ¬first.toNat ≤ 183 := by omega
  have hfull : ¬1 + (first.toNat - 192) ≤ tail.length + 1 := by
    omega
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, h1, h2, hf, explicitHeader, hfull, Except.mapError,
    Except.bind, Bind.bind, heapWordResult, heapU8ErrorCode, DecodeError.code, RlpError.code]

end CaseStudies.AlloyRlp.Proofs
