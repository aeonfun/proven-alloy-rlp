module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendListContract
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderErrors
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendEmptySuccess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem append_list_zero_prefix (first : UInt8) (tail : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader (first :: tail) = .ok (header, off))
    (hl : header.list = true) (hz : header.payloadLength = 0) : first.toNat = 192 := by
  simp only [decodeHeader, explicitHeader] at ho
  repeat' split at ho
  all_goals simp_all
  all_goals try (rcases ho with ⟨rfl, rfl⟩)
  all_goals simp_all
  all_goals omega

/-- Exact reviewed-contract partial theorem for every input whose maximal
successful prefix fits the caller's existing vector. It includes all header
errors, empty lists, arbitrary integers, and errors after partial appends.
The unrestricted theorem still requires the real growth composition. -/
theorem append_noalloc_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
    (capacity : Nat) (oldConsumed oldError : BitVec 64)
    (hroom : (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length ≤ capacity) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)) := by
  cases ho : decodeHeader bytes with
  | error e =>
    have hd : decodeBytesList bytes = .error (.header e) := by
      simp [decodeBytesList, decodeBytes, ho, Except.mapError, Except.bind, Bind.bind]
    exact append_header_errors_placed h bytes (.header e) hd old data capacity oldConsumed oldError
  | ok result =>
    rcases result with ⟨header, off⟩
    by_cases hl : header.list = true
    · by_cases hz : header.payloadLength = 0
      · cases bytes with
        | nil => simp [decodeHeader] at ho
        | cons first tail =>
          have hp := append_list_zero_prefix first tail header off ho hl hz
          have he : first = 192 := UInt8.toNat_inj.mp hp
          subst first
          exact append_emptyList_placed h tail old data capacity oldConsumed oldError
      · exact append_list_noalloc_placed h bytes old data capacity oldConsumed oldError header off ho hl
          (by omega) hroom
    · have hf : header.list = false := by cases hflag : header.list <;> simp_all
      have hd : decodeBytesList bytes = .error .unexpectedString := by
        simp [decodeBytesList, decodeBytes, ho, hf, Except.mapError, Except.bind, Bind.bind]
      exact append_header_errors_placed h bytes .unexpectedString hd old data capacity oldConsumed oldError

end CaseStudies.AlloyRlp.Proofs
