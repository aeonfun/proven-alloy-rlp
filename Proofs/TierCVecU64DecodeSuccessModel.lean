module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeOutput

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Successful reviewed word-vector decoding exposes the canonical outer header
and the arbitrary reviewed child parse, without an extra representation premise. -/
theorem tierCVecU64_decode_success_cases (bytes : List UInt8) (values : List Nat) (consumed : Nat)
    (ho : decodeVecU64 bytes = .ok (values, consumed)) :
    ∃ (header : Header) (off : Nat), decodeHeader bytes = .ok (header, off) ∧
      header.list = true ∧ consumed = off + header.payloadLength ∧
      decodeUIntItems 8 ((bytes.drop off).take header.payloadLength).length
        ((bytes.drop off).take header.payloadLength) = .ok values := by
  cases hb : decodeBytesList bytes with
  | error e => simp [decodeVecU64, decodeUIntList, hb, Except.bind, Bind.bind] at ho
  | ok pair =>
    obtain ⟨payload, used⟩ := pair
    cases hi : decodeUIntItems 8 payload.length payload with
    | error e => simp [decodeVecU64, decodeUIntList, hb, hi, Except.bind, Bind.bind] at ho
    | ok decoded =>
      have he : decoded = values ∧ used = consumed := by
        simpa [decodeVecU64, decodeUIntList, hb, hi, Except.bind, Bind.bind] using ho
      cases hh : decodeHeader bytes with
      | error e => simp [decodeBytesList, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind] at hb
      | ok pair =>
        obtain ⟨header, off⟩ := pair
        cases hl : header.list with
        | false => simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
        | true =>
          simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact ⟨header, off, rfl, hl, he.2.symm, by simpa only [he.1] using hi⟩

end CaseStudies.AlloyRlp.Proofs
