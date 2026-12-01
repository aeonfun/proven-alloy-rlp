module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderContract
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderModel
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeaderPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Complete actual export execution on an empty wire input, against every
clause of the reviewed append contract and for every initially owned vector. -/
theorem append_empty_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h [] old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h [] old data capacity oldConsumed oldError 2 (by decide)
  · simp only [decodeAppendU64_empty, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_empty_pure

/-- Complete header type-mismatch return, preserving arbitrary initialized
values, capacity, spare bytes, budget and entry record words. -/
theorem append_literal_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: tail) old data capacity oldConsumed oldError 6 (by decide)
  · simpa only [appendWrapperErrorCode] using decodeAppendU64_literal (old.map BitVec.toNat) first tail hp
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_literal_pure first tail hp

theorem append_shortString_model (old : List Nat) (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    decodeAppendU64 old (first :: tail) =
      ⟨old, 0, if first.toNat - 128 ≤ tail.length then 8 else 1⟩ := by
  have hsize : first.toNat - 128 ≠ 1 := by omega
  by_cases hf : first.toNat - 128 ≤ tail.length
  all_goals simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader,
    show ¬first.toNat < 128 by omega, hp.2, hsize, explicitHeader,
    show (1 + (first.toNat - 128) ≤ tail.length + 1) ↔
      first.toNat - 128 ≤ tail.length by omega,
    hf, Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

/-- Both complete and truncated short-string headers return through the real
export while preserving the arbitrary entry vector and unchanged heap budget. -/
theorem append_shortString_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: tail) old data capacity oldConsumed oldError
    (if first.toNat - 128 ≤ tail.length then 6 else 2)
    (by split <;> decide)
  · rw [append_shortString_model (old.map BitVec.toNat) first tail hp hne]
    by_cases hf : first.toNat - 128 ≤ tail.length <;> simp [hf, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_shortString_pure first tail hp hne

theorem append_81_model (old : List Nat) (second : UInt8) (tail : List UInt8) :
    decodeAppendU64 old (129 :: second :: tail) =
      ⟨old, 0, if second.toNat < 128 then 2 else 8⟩ := by
  by_cases hp : second.toNat < 128
  all_goals simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hp,
    explicitHeader, Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

/-- Every two-byte `81 b` header, including the canonicality error, satisfies
all reviewed append ownership and accounting clauses on the actual wrapper. -/
theorem append_81_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (second : UInt8) (tail : List UInt8)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (129 :: second :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (129 :: second :: tail) old data capacity oldConsumed oldError
    (if second.toNat < 128 then 3 else 6) (by split <;> decide)
  · rw [append_81_model (old.map BitVec.toNat) second tail]
    by_cases hp : second.toNat < 128 <;> simp [hp, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_81_pure second tail

/-- All sixteen long prefixes with truncated length fields satisfy the exact
reviewed contract, for every initially owned vector and arbitrary entry words. -/
theorem append_long_truncated_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < appendLongWidth first)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: tail) old data capacity oldConsumed oldError 2 (by decide)
  · exact decodeAppendU64_long_truncated (old.map BitVec.toNat) first tail hp hf
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_long_truncated_pure first tail hp hf

/-- Complete leading-zero length fields of every width return the exact
reviewed error and retain the old vector allocation unchanged. -/
theorem append_long_zero_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : appendLongWidth first ≤ tail.length + 1)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: 0 :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: 0 :: tail) old data capacity oldConsumed oldError 1 (by decide)
  · exact decodeAppendU64_long_zero (old.map BitVec.toNat) first tail hp hf
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_long_zero_pure first tail hp hf

end CaseStudies.AlloyRlp.Proofs

