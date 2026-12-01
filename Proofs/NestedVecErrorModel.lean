module

public import CaseStudies.AlloyRlp.Proofs.NestedChildDecodeErrorModel
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs

/-- The reviewed payload extractor cannot produce UTF-8, boolean or custom
errors. This bound is derived from the specification for either outer kind. -/
theorem nestedDecode_bytes_error_bound (isList : Bool) (bytes : List UInt8) (e : DecodeError)
    (he : decodeBytes isList bytes = .error e) : e.code ≤ 9 := by
  cases hh : decodeHeader bytes with
  | error err =>
    have he' : DecodeError.header err = e := by
      simpa [decodeBytes, hh, Except.mapError, Except.bind, Bind.bind] using he
    subst e
    cases err <;> decide
  | ok pair =>
    rcases pair with ⟨header, off⟩
    cases hl : header.list <;> cases hi : isList <;>
      simp [decodeBytes, hh, hl, hi, Except.mapError, Except.bind, Bind.bind] at he
    all_goals subst e; decide

/-- Integer scalar failures add only overflow or a leading-zero failure. -/
theorem nestedDecode_uint_error_bound (width : Nat) (bytes : List UInt8) (e : DecodeError)
    (he : decodeUInt width bytes = .error e) : e.code ≤ 9 := by
  cases hb : decodeBytes false bytes with
  | error err =>
    have he' : err = e := by simpa [decodeUInt, hb, Except.bind, Bind.bind] using he
    subst err
    exact nestedDecode_bytes_error_bound false bytes e hb
  | ok pair =>
    rcases pair with ⟨payload, consumed⟩
    by_cases hw : width < payload.length
    · have he' : DecodeError.overflow = e := by simpa [decodeUInt, hb, hw, Except.bind, Bind.bind] using he
      subst e
      decide
    · by_cases hz : payload.head? = some 0
      · have he' : DecodeError.header .leadingZero = e := by
          simpa [decodeUInt, hb, hw, hz, Except.bind, Bind.bind] using he
        subst e
        decide
      · simp [decodeUInt, hb, hw, hz, Except.bind, Bind.bind] at he

/-- Every actual Vec<u8> child error has a reviewed error code at most nine,
including malformed headers and arbitrarily late scalar errors. -/
theorem nestedDecode_child_error_bound (bytes : List UInt8) (e : DecodeError)
    (he : decodeVecU8 bytes = .error e) : e.code ≤ 9 := by
  rcases nestedChild_decode_error_cases bytes e he with hh | ⟨header, off, hh, hl, hi⟩
  · exact nestedDecode_bytes_error_bound true bytes e hh
  · obtain ⟨values, bad, hbytes, hbad, herr⟩ := heap_u8_items_error_prefix
      ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength) e (by omega) hi
    exact nestedDecode_uint_error_bound 1 bad e herr

/-- The two tables' differing final slot is unreachable for this child type.
This is a proved consequence of the reviewed model, not an input restriction. -/
theorem nestedDecode_child_error_ordinal (bytes : List UInt8) (e : DecodeError) (index : Nat)
    (he : decodeVecU8 bytes = .error e) (hi : index < 10)
    (hc : heapU8ErrorCode index = e.code) : index < 8 := by
  have hb := nestedDecode_child_error_bound bytes e he
  by_cases h8 : index = 8
  · subst index
    change 10 = e.code at hc
    omega
  · by_cases h9 : index = 9
    · subst index
      change 11 = e.code at hc
      omega
    · omega

theorem nestedDecode_child_error_table (bytes : List UInt8) (e : DecodeError) (index : Nat)
    (he : decodeVecU8 bytes = .error e) (hi : index < 10)
    (hc : heapU8ErrorCode index = e.code) : nestedDecodeErrorCode index = e.code := by
  rw [nestedDecodeErrorCode_eq_heap index (by have h := nestedDecode_child_error_ordinal bytes e index he hi hc; omega)]
  exact hc

end CaseStudies.AlloyRlp.Proofs
