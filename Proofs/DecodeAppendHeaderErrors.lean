module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongCases
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

theorem append_81_empty_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h [129] old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h [129] old data capacity oldConsumed oldError 2 (by decide)
  · rfl
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_81_empty_pure

theorem append_shortList_truncated_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8)
    (hp : 193 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: tail) old data capacity oldConsumed oldError 2 (by decide)
  · have hlit : ¬first.toNat < 128 := by omega
    have hs : ¬first.toNat ≤ 183 := by omega
    have hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247 := by omega
    have hfull : ¬1 + (first.toNat - 192) ≤ (first :: tail).length := by
      simp only [List.length_cons]; omega
    simp only [List.length_cons] at hfull
    simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hlit, hs, hl,
      explicitHeader, hfull, Except.mapError, Except.bind, Bind.bind, DecodeError.code,
      RlpError.code, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_shortList_truncated_pure first tail hp hf

/-- Every failure of the reviewed outer-list parser follows a proved complete
machine path satisfying all append contract clauses. No integer success,
allocation success, fresh-vector or additional resource premise is assumed. -/
theorem append_header_errors_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes : List UInt8) (e : DecodeError) (hd : decodeBytesList bytes = .error e)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)) := by
  cases bytes with
  | nil => exact append_empty_placed h old data capacity oldConsumed oldError
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · exact append_literal_placed h first tail hlit old data capacity oldConsumed oldError
    · by_cases hs : first.toNat ≤ 183
      · by_cases h81 : first.toNat = 129
        · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
          subst first
          cases tail with
          | nil => exact append_81_empty_placed h old data capacity oldConsumed oldError
          | cons second rest => exact append_81_placed h second rest old data capacity oldConsumed oldError
        · exact append_shortString_placed h first tail ⟨by omega, hs⟩ h81 old data capacity oldConsumed oldError
      · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
        · by_cases hf : tail.length < first.toNat - 192
          · exact append_shortList_truncated_placed h first tail ⟨by omega, hl.2⟩ hf
              old data capacity oldConsumed oldError
          · have hfull : 1 + (first.toNat - 192) ≤ (first :: tail).length := by
              simp only [List.length_cons]; omega
            simp only [List.length_cons] at hfull
            simp [decodeBytesList, decodeBytes, decodeHeader, hlit, hs, hl, explicitHeader,
              hfull, Except.mapError, Except.bind, Bind.bind] at hd
        · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
          have hn : HeapVecU8HeaderOnly (first :: tail) := by
            intro header off hh hlist
            simp [decodeBytesList, decodeBytes, hh, hlist, Except.mapError,
              Except.bind, Bind.bind] at hd
          have he := heapVecU8_headerOnly_long first tail hp hn
          exact append_long_noalloc_placed h first tail hp
            (by simpa only [heapLongWidth, appendLongWidth] using he)
            old data capacity oldConsumed oldError

end CaseStudies.AlloyRlp.Proofs
