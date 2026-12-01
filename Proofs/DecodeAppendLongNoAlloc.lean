module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAlloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Noncanonical one-byte long lengths return the reviewed size error without
changing an existing vector, including all its reserved but uninitialized bytes. -/
theorem append_long_small_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: second :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: second :: tail) old data capacity oldConsumed oldError 4 (by decide)
  · exact decodeAppendU64_long_one_small (old.map BitVec.toNat) first second tail hp hs
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_long_one_small_pure first second tail hp hs

/-- The complete optimized one-byte long-header error path through the actual
wrapper, with both payload truncation and string/list mismatch outcomes. -/
theorem append_long_one_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248) (hs : 56 ≤ second.toNat)
    (he : first.toNat = 184 ∨ tail.length < second.toNat)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: second :: tail) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: second :: tail) old data capacity oldConsumed oldError
    (if second.toNat ≤ tail.length then 6 else 2) (by split <;> decide)
  · have hn : second ≠ 0 := by intro heq; subst second; simp at hs
    have he' : first.toNat < 248 ∨ tail.length < bigEndian [second] := by
      simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
      omega
    have hm := decodeAppendU64_long_field (old.map BitVec.toNat) first [second] tail
      (by simp) (by simpa using hp) (by simpa using hn) (by simpa [bigEndian] using hs)
      he'
    simp only [List.cons_append, List.nil_append, bigEndian, List.foldl_cons,
      List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hm
    rw [hm]
    by_cases hf : second.toNat ≤ tail.length <;> simp [hf, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_long_one_payload_pure first second tail hp hs he

/-- Every optimized REV or accumulated two-to-eight-byte long-field error
satisfies the exact reviewed append contract for every initially owned vector. -/
theorem append_long_field_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (field tail : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (he : first.toNat < 248 ∨ tail.length < bigEndian field)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: (field ++ tail)) old data capacity oldConsumed oldError)) := by
  apply append_header_error_contract h (first :: (field ++ tail)) old data capacity oldConsumed oldError
    (if bigEndian field ≤ tail.length then 6 else 2) (by split <;> decide)
  · rw [decodeAppendU64_long_field (old.map BitVec.toNat) first field tail
      ⟨by omega, hw.2⟩ hp hz (append_long_field_large field hw.1 hz) he]
    by_cases hf : bigEndian field ≤ tail.length <;> simp [hf, appendWrapperErrorCode]
  · simpa only [Program.fnAddr_rebase, tchPurePC0_fnOff_0x0, BitVec.add_zero] using
      appendCore_long_field_error_pure first field tail hw hp hz he

end CaseStudies.AlloyRlp.Proofs
