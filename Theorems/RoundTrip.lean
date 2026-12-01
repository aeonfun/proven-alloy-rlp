module

public import CaseStudies.AlloyRlp.Spec.Encode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Positional base-256 digits reconstruct every 64-bit natural without a
leading zero. The eight cases are digit widths, not sampled integer values. -/
private theorem minimalBE_properties (n : Nat) (hn : n < 2^64) :
    bigEndian (minimalBE n) = n ∧ (minimalBE n).length ≤ 8 ∧
      (minimalBE n).head? ≠ some 0 := by
  by_cases hz : n = 0
  · subst n
    simp [minimalBE, bigEndian]
  have hl : n.log2 < 64 := (Nat.log2_lt hz).2 hn
  have hk : n.log2 / 8 = 0 ∨ n.log2 / 8 = 1 ∨ n.log2 / 8 = 2 ∨
      n.log2 / 8 = 3 ∨ n.log2 / 8 = 4 ∨ n.log2 / 8 = 5 ∨
      n.log2 / 8 = 6 ∨ n.log2 / 8 = 7 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk <;>
    have hlo := Nat.log2_self_le hz <;>
    have hhi := Nat.lt_log2_self (n := n)
  all_goals
    have hlow : 2 ^ (8 * (n.log2 / 8)) ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hlo
    have hupp : n < 2 ^ (8 * (n.log2 / 8 + 1)) :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [hk] at hlow hupp
    simp [minimalBE, hz, hk, List.range_succ, bigEndian,
      UInt8.ofNat_eq_iff_mod_eq_toNat]
    omega

private theorem decodeHeader_encodeStringHeader (bytes : List UInt8)
    (hn : bytes.length < 2^64)
    (hc : ¬ (bytes.length = 1 ∧ (bytes.head?.map UInt8.toNat).getD 128 < 128)) :
    decodeHeader (encodeHeader ⟨false, bytes.length⟩ ++ bytes) =
      .ok (⟨false, bytes.length⟩, headerLength ⟨false, bytes.length⟩) := by
  by_cases hs : bytes.length < 56
  · have hp : 128 + bytes.length < 256 := by omega
    simp [encodeHeader, headerLength, hs, decodeHeader, Nat.mod_eq_of_lt hp,
      show ¬ 128 + bytes.length < 128 by omega,
      show 128 + bytes.length ≤ 183 by omega, hc, explicitHeader]
    omega
  · obtain ⟨hvalue, hlen, hhead⟩ := minimalBE_properties bytes.length hn
    have hpos : 0 < (minimalBE bytes.length).length := by
      cases hd : minimalBE bytes.length with
      | nil => simp [hd, bigEndian] at hvalue; omega
      | cons b bs => simp
    have hp : 183 + (minimalBE bytes.length).length < 256 := by omega
    have hprefix : encodeHeader ⟨false, bytes.length⟩ =
        UInt8.ofNat (183 + (minimalBE bytes.length).length) :: minimalBE bytes.length := by
      simp [encodeHeader, hs]
    rw [hprefix]
    simp [decodeHeader, Nat.mod_eq_of_lt hp,
      show ¬ 183 + (minimalBE bytes.length).length < 128 by omega,
      show ¬ 183 + (minimalBE bytes.length).length ≤ 183 by omega,
      show ¬ 192 ≤ 183 + (minimalBE bytes.length).length by omega,
      show ¬ 248 ≤ 183 + (minimalBE bytes.length).length by omega,
      hhead, hvalue, show ¬ 2^64 ≤ bytes.length by omega,
      show ¬ bytes.length ≤ 55 by omega, explicitHeader, headerLength, hprefix]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem decodeBytes_encodeStringHeader (bytes : List UInt8)
    (hn : bytes.length < 2^64)
    (hc : ¬ (bytes.length = 1 ∧ (bytes.head?.map UInt8.toNat).getD 128 < 128)) :
    decodeBytes false (encodeHeader ⟨false, bytes.length⟩ ++ bytes) =
      .ok (bytes, (encodeHeader ⟨false, bytes.length⟩ ++ bytes).length) := by
  simp [decodeBytes, decodeHeader_encodeStringHeader bytes hn hc, headerLength,
    Except.mapError, Bind.bind, Except.bind]

private theorem decodeBytes_encodeBytes (bytes : List UInt8) (hn : bytes.length < 2^64) :
    decodeBytes false (encodeBytes bytes) = .ok (bytes, (encodeBytes bytes).length) := by
  cases bytes with
  | nil =>
    exact decodeBytes_encodeStringHeader [] hn (by simp)
  | cons b bs =>
    cases bs with
    | nil =>
      by_cases hb : b.toNat < 128
      · simp [encodeBytes, hb, decodeBytes, decodeHeader, Except.mapError, Bind.bind,
          Except.bind]
      · simpa [encodeBytes, encodeHeader, hb] using
          decodeBytes_encodeStringHeader [b] hn (by simpa using hb)
    | cons c cs =>
      exact decodeBytes_encodeStringHeader (b :: c :: cs) hn (by simp)

/-- Every RLP-representable byte string, including arbitrary binary data,
round-trips through the pure specs with exact (no trailing bytes) decoding. -/
theorem bytesRoundTrip : BytesRoundTrip := by
  intro bytes hn
  simp [decodeExact, decodeBytes_encodeBytes bytes hn, Bind.bind, Except.bind]

/-- All 2^64 unsigned values round-trip through canonical integer encoding
and exact decoding. No assumption about the machine-code exports is used. -/
theorem u64RoundTrip : U64RoundTrip := by
  intro n
  obtain ⟨hvalue, hlen, hhead⟩ := minimalBE_properties n.val n.isLt
  have hbound : (minimalBE n.val).length < 2^64 := by omega
  simp [decodeExactU64, decodeU64, decodeUInt, encodeU64, encodeUInt,
    decodeBytes_encodeBytes (minimalBE n.val) hbound, hvalue, hhead,
    show ¬ 8 < (minimalBE n.val).length by omega,
    decodeExact, Bind.bind, Except.bind]

private theorem decodeBytes_short_prefix (bytes suffix : List UInt8)
    (hlen : bytes.length ≤ 8) :
    decodeBytes false (encodeBytes bytes ++ suffix) =
      .ok (bytes, (encodeBytes bytes).length) := by
  cases bytes with
  | nil =>
    simp [encodeBytes, encodeHeader, decodeBytes, decodeHeader, explicitHeader,
      Except.mapError, Except.bind, Bind.bind]
  | cons b bs =>
    cases bs with
    | nil =>
      by_cases hb : b.toNat < 128
      · simp [encodeBytes, hb, decodeBytes, decodeHeader,
          Except.mapError, Except.bind, Bind.bind]
      · simp [encodeBytes, hb, decodeBytes, decodeHeader, explicitHeader,
          Except.mapError, Except.bind, Bind.bind]
    | cons c cs =>
      have hp : 128 + (b :: c :: cs).length < 256 := by
        simp only [List.length_cons] at *; omega
      have hs : (b :: c :: cs).length < 56 := by omega
      simp only [encodeBytes, encodeHeader, hs, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append]
      simp only [List.length_cons] at hp hs hlen
      have hlo : ¬128 + (cs.length + 1 + 1) < 128 := by omega
      have hhi : 128 + (cs.length + 1 + 1) ≤ 183 := by omega
      have hfit : 1 + (cs.length + 1 + 1) ≤ cs.length + suffix.length + 1 + 1 + 1 := by omega
      simp [decodeBytes, decodeHeader, explicitHeader, Nat.mod_eq_of_lt hp,
        hlo, hhi, hfit, Except.mapError, Except.bind, Bind.bind]
      omega

/-- A canonical u64 at the front of a stream decodes independently of every
following byte, including malformed later items. This is not exact decoding. -/
theorem u64DecodePrefix (value : Fin (2^64)) (suffix : List UInt8) :
    decodeU64 (encodeU64 value.val ++ suffix) =
      .ok (value.val, (encodeU64 value.val).length) := by
  obtain ⟨hv, hl, hh⟩ := minimalBE_properties value.val value.isLt
  simp [decodeU64, decodeUInt, encodeU64, encodeUInt,
    decodeBytes_short_prefix (minimalBE value.val) suffix hl, hv, hh,
    show ¬8 < (minimalBE value.val).length by omega, Except.bind, Bind.bind]

end CaseStudies.AlloyRlp
