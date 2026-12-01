module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderSuccess
public import CaseStudies.AlloyRlp.Proofs.PayloadModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Empty successful lists have exactly the canonical c0 header. -/
theorem nestedChild_empty_header_shape (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hz : header.payloadLength = 0) : ∃ suffix, bytes = 192 :: suffix ∧ off = 1 := by
  cases bytes with
  | nil => simp [decodeHeader] at ho
  | cons first tail =>
    refine ⟨tail, ?_, ?_⟩
    all_goals
      simp only [decodeHeader, explicitHeader] at ho
      repeat' split at ho
      all_goals simp_all
      all_goals rcases ho with ⟨rfl, rfl⟩
      all_goals simp_all
      all_goals try omega
    have hf : first.toNat = 192 := by omega
    have he : first = 192 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hf)
    simp only [he]

/-- Successful reviewed child decoding supplies every header/items invariant
used by the actual machine loop, with no independent wire-shape premise. -/
theorem nestedChild_decode_success_cases (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed)) :
    ∃ (header : Header) (off : Nat), decodeHeader bytes = .ok (header, off) ∧
      header.list = true ∧ consumed = off + header.payloadLength ∧
      decodeUIntItems 1 ((bytes.drop off).take header.payloadLength).length
        ((bytes.drop off).take header.payloadLength) = .ok (values.map UInt8.toNat) := by
  cases hb : decodeBytesList bytes with
  | error err => simp [decodeVecU8, decodeUIntList, hb, Except.bind, Bind.bind, Except.map] at ho
  | ok pair =>
    rcases pair with ⟨pay, used⟩
    cases hi : decodeUIntItems 1 pay.length pay with
    | error err => simp [decodeVecU8, decodeUIntList, hb, hi, Except.bind, Bind.bind, Except.map] at ho
    | ok nums =>
      have he : nums.map UInt8.ofNat = values ∧ used = consumed := by
        simpa [decodeVecU8, decodeUIntList, hb, hi, Except.bind, Bind.bind, Except.map] using ho
      obtain ⟨decoded, hnums, hwire⟩ := heap_u8_items_success_wire pay.length pay nums hi
      have hv : decoded = values := by
        have hr : (decoded.map UInt8.toNat).map UInt8.ofNat = decoded := by
          clear hnums hwire
          induction decoded with
          | nil => rfl
          | cons v vs ih => simp only [List.map_cons, UInt8.ofNat_toNat, ih]
        exact hr.symm.trans (by simpa only [hnums] using he.1)
      have hn : nums = values.map UInt8.toNat := hnums.trans (congrArg (List.map UInt8.toNat) hv)
      cases hh : decodeHeader bytes with
      | error err => simp [decodeBytesList, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind] at hb
      | ok pair =>
        rcases pair with ⟨header, off⟩
        cases hl : header.list with
        | false => simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
        | true =>
          simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact ⟨header, off, rfl, hl, he.2.symm, hn ▸ hi⟩

end CaseStudies.AlloyRlp.Proofs
