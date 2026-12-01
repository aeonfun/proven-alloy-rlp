module

public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs

/-- A reviewed child error is either an outer header/kind failure, or an
actual scalar-items failure under a successfully decoded list header. This
partition follows solely from the independent wire specification. -/
theorem nestedChild_decode_error_cases (bytes : List UInt8) (e : DecodeError)
    (he : decodeVecU8 bytes = .error e) :
    decodeBytesList bytes = .error e ∨
      ∃ (header : Header) (off : Nat), decodeHeader bytes = .ok (header, off) ∧
        header.list = true ∧ decodeUIntItems 1 ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength) = .error e := by
  cases hb : decodeBytesList bytes with
  | error err =>
    have herr : err = e := by
      simpa [decodeVecU8, decodeUIntList, hb, Except.bind, Bind.bind, Except.map] using he
    subst err
    exact Or.inl rfl
  | ok pair =>
    rcases pair with ⟨pay, consumed⟩
    cases hi : decodeUIntItems 1 pay.length pay with
    | ok values => simp [decodeVecU8, decodeUIntList, hb, hi, Except.bind, Bind.bind, Except.map] at he
    | error err =>
      have herr : err = e := by
        simpa [decodeVecU8, decodeUIntList, hb, hi, Except.bind, Bind.bind, Except.map] using he
      subst err
      cases hh : decodeHeader bytes with
      | error err => simp [decodeBytesList, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind] at hb
      | ok pair =>
        rcases pair with ⟨header, off⟩
        cases hl : header.list with
        | false => simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
        | true =>
          simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind] at hb
          rcases hb with ⟨rfl, rfl⟩
          exact Or.inr ⟨header, off, rfl, hl, hi⟩

end CaseStudies.AlloyRlp.Proofs
