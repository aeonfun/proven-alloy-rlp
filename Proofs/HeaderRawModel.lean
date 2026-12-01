module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem header_progress (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) :
    0 < off + header.payloadLength ∧ off + header.payloadLength ≤ bytes.length := by
  refine ⟨?_, decodeHeader_bounds bytes header off ho⟩
  cases bytes with
  | nil => simp [decodeHeader] at ho
  | cons first tail =>
    simp only [decodeHeader, explicitHeader] at ho
    repeat' split at ho
    all_goals simp_all
    all_goals try (rcases ho with ⟨rfl, rfl⟩)
    all_goals simp_all
    all_goals omega

/-- Fuel at least the remaining byte count never changes the partition. -/
theorem spans_fuel (bytes : List UInt8) (offset fuel other : Nat)
    (hf : bytes.length ≤ fuel) (hg : bytes.length ≤ other) :
    rawItemSpans fuel offset bytes = rawItemSpans other offset bytes := by
  induction fuel generalizing bytes offset other with
  | zero =>
    have hb : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bytes
    simp [rawItemSpans]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [rawItemSpans]
    | cons first tail =>
      cases other with
      | zero => simp at hg
      | succ other =>
        simp only [rawItemSpans]
        cases hd : decodeHeader (first :: tail) with
        | error e => simp [Except.mapError, Except.bind, Bind.bind]
        | ok result =>
          rcases result with ⟨header, off⟩
          have hp := header_progress (first :: tail) header off hd
          have hr := ih ((first :: tail).drop (off + header.payloadLength))
            (offset + (off + header.payloadLength)) other
            (by simp only [List.length_drop, List.length_cons] at *; omega)
            (by simp only [List.length_drop, List.length_cons] at *; omega)
          simp [Except.mapError, Except.bind, Bind.bind, hr]

/-- One machine iteration may recurse with the remaining slice's own length. -/
theorem spans_cons (first : UInt8) (tail : List UInt8) (offset : Nat) :
    rawItemSpans (first :: tail).length offset (first :: tail) =
      (do
        let (header, off) ← (decodeHeader (first :: tail)).mapError DecodeError.header
        let size := off + header.payloadLength
        let rest := (first :: tail).drop size
        let spans ← rawItemSpans rest.length (offset + size) rest
        .ok ((offset, size) :: spans)) := by
  simp only [List.length_cons, rawItemSpans]
  cases hd : decodeHeader (first :: tail) with
  | error e => simp [Except.mapError, Except.bind, Bind.bind]
  | ok result =>
    rcases result with ⟨header, off⟩
    have hp := header_progress (first :: tail) header off hd
    have hr := spans_fuel ((first :: tail).drop (off + header.payloadLength))
      (offset + (off + header.payloadLength)) tail.length
      ((first :: tail).drop (off + header.payloadLength)).length
      (by simp only [List.length_drop, List.length_cons] at *; omega) (by omega)
    simp [Except.mapError, Except.bind, Bind.bind, hr]

/-- Every successful shallow partition covers the payload exactly. Each
descriptor is nonempty and lies inside the original payload interval. -/
theorem spans_shape (fuel offset : Nat) (bytes : List UInt8) (spans : List (Nat × Nat))
    (hs : rawItemSpans fuel offset bytes = .ok spans) :
    (spans.map Prod.snd).sum = bytes.length ∧ spans.length ≤ bytes.length ∧
      ∀ span ∈ spans, 0 < span.2 ∧ offset ≤ span.1 ∧
        span.1 + span.2 ≤ offset + bytes.length := by
  induction fuel generalizing offset bytes spans with
  | zero =>
    cases bytes with
    | nil => simp [rawItemSpans] at hs; subst spans; simp
    | cons first tail => simp [rawItemSpans] at hs
  | succ fuel ih =>
    cases bytes with
    | nil => simp [rawItemSpans] at hs; subst spans; simp
    | cons first tail =>
      cases hd : decodeHeader (first :: tail) with
      | error e => simp [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind] at hs
      | ok result =>
        rcases result with ⟨header, off⟩
        have hp := header_progress (first :: tail) header off hd
        simp only [List.length_cons] at hp
        cases ht : rawItemSpans fuel (offset + (off + header.payloadLength))
            ((first :: tail).drop (off + header.payloadLength)) with
        | error e => simp [rawItemSpans, hd, ht, Except.mapError, Except.bind, Bind.bind] at hs
        | ok rest =>
          simp only [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind, ht,
            Except.ok.injEq] at hs
          subst spans
          obtain ⟨hsum, hcount, hspans⟩ := ih _ _ rest ht
          simp only [List.length_drop, List.length_cons] at hsum hcount
          refine ⟨?_, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
          · simp only [List.length_cons]
            omega
          · intro span hmem
            simp only [List.length_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem
            · exact ⟨hp.1, Nat.le_refl _, by simp only [List.length_cons] at *; omega⟩
            · obtain ⟨hpos, hlo, hhi⟩ := hspans span hmem
              simp only [List.length_drop, List.length_cons] at hhi
              exact ⟨hpos, by omega, by omega⟩

/-- An empty successful descriptor array occurs precisely for an empty payload. -/
theorem spans_empty_iff (fuel offset : Nat) (bytes : List UInt8)
    (hf : bytes.length ≤ fuel) :
    rawItemSpans fuel offset bytes = .ok [] ↔ bytes = [] := by
  constructor
  · intro hs
    have ht := (spans_shape fuel offset bytes [] hs).1
    simp only [List.map_nil, List.sum_nil] at ht
    exact List.eq_nil_of_length_eq_zero ht.symm
  · rintro rfl
    simp [rawItemSpans]

/-- Moving the original input origin changes only descriptor offsets. The
validation result, lengths and item count are identical in both passes. -/
theorem spans_translate (fuel offset delta : Nat) (bytes : List UInt8) :
    rawItemSpans fuel (delta + offset) bytes =
      (rawItemSpans fuel offset bytes).map
        (List.map fun span => (delta + span.1, span.2)) := by
  induction fuel generalizing offset bytes with
  | zero => cases bytes <;> simp [rawItemSpans, Except.map]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [rawItemSpans, Except.map]
    | cons first tail =>
      cases hd : decodeHeader (first :: tail) with
      | error e => simp [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind, Except.map]
      | ok result =>
        rcases result with ⟨header, off⟩
        simp only [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind]
        rw [Nat.add_assoc, ih]
        cases hr : rawItemSpans fuel (offset + (off + header.payloadLength))
            ((first :: tail).drop (off + header.payloadLength)) <;>
          simp [Except.map, Except.bind, Bind.bind]

theorem rawRecord_length (data capacity : Nat) (r : RawResult) :
    (rawRecord data capacity r).length = 56 := by
  simp [rawRecord, wordLE_length]

theorem rawSpanBytes_length (spans : List (Nat × Nat)) :
    (rawSpanBytes spans).length = 16 * spans.length := by
  induction spans with
  | nil => simp [rawSpanBytes]
  | cons span spans ih =>
    simp only [rawSpanBytes, List.map_cons, List.flatten_cons, List.length_append,
      wordLE_length] at *
    simp only [List.length_cons]
    omega

theorem raw_record_words (p : BitVec 64) (data capacity : Nat) (r : RawResult) :
    pointsToBytes p ((rawRecord data capacity r).map UInt8.toBitVec) =
      (p ↦₆₄ BitVec.ofNat 64 r.kind) ∗
      ((p + 8#64) ↦₆₄ BitVec.ofNat 64 r.offset) ∗
      ((p + 16#64) ↦₆₄ BitVec.ofNat 64 r.length) ∗
      ((p + 24#64) ↦₆₄ BitVec.ofNat 64 data) ∗
      ((p + 32#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((p + 40#64) ↦₆₄ BitVec.ofNat 64 r.consumed) ∗
      ((p + 48#64) ↦₆₄ BitVec.ofNat 64 r.error) := by
  simp only [rawRecord, List.map_append, pointsToBytes_append,
    List.length_append, List.length_map, wordLE_length]
  simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes, Nat.reduceAdd]
  ac_rfl

theorem budget_unchanged (h : HeapContext) (n : Nat) :
    TierCHeapBudgetPost h n [] [] h.budget := by
  simp [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, tierCPeakCount,
    tierCPeakCost, Nat.le_max_left]

theorem budget_zero (h : HeapContext) (n : Nat) :
    TierCHeapBudgetPost h n [] [0] h.budget := by
  simp [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, tierCPeakCount,
    tierCPeakCost, Nat.le_max_left]

theorem raw_empty : decodeRawResult [] = { error := 1 } := by rfl

theorem raw_literal (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    decodeRawResult (first :: tail) = { length := 1, consumed := 1 } := by
  simp [decodeRawResult, decodeRaw, decodeHeader, hp, Except.mapError,
    Except.bind, Bind.bind]

theorem raw_header_error (bytes : List UInt8) (e : RlpError)
    (he : decodeHeader bytes = .error e) :
    decodeRawResult bytes = { error := e.code } := by
  simp [decodeRawResult, decodeRaw, he, Except.mapError, Except.bind, Bind.bind,
    DecodeError.code]

theorem raw_string (bytes : List UInt8) (header : Header) (offset : Nat)
    (hh : decodeHeader bytes = .ok (header, offset)) (hl : header.list = false) :
    decodeRawResult bytes =
      { offset, length := header.payloadLength, consumed := offset + header.payloadLength } := by
  have hb := decodeHeader_bounds bytes header offset hh
  have hn : ((bytes.drop offset).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  simp [decodeRawResult, decodeRaw, hh, hl, hn, Except.mapError, Except.bind, Bind.bind]

theorem raw_list (bytes : List UInt8) (header : Header) (offset : Nat)
    (spans : List (Nat × Nat))
    (hh : decodeHeader bytes = .ok (header, offset)) (hl : header.list = true)
    (hs : rawItemSpans header.payloadLength offset
      ((bytes.drop offset).take header.payloadLength) = .ok spans) :
    decodeRawResult bytes =
      { kind := 1, length := spans.length, spans, consumed := offset + header.payloadLength } := by
  have hb := decodeHeader_bounds bytes header offset hh
  have hn : ((bytes.drop offset).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  simp [decodeRawResult, decodeRaw, hh, hl, hn, hs, Except.mapError, Except.bind, Bind.bind]

theorem raw_list_error (bytes : List UInt8) (header : Header) (offset : Nat) (e : DecodeError)
    (hh : decodeHeader bytes = .ok (header, offset)) (hl : header.list = true)
    (hs : rawItemSpans header.payloadLength offset
      ((bytes.drop offset).take header.payloadLength) = .error e) :
    decodeRawResult bytes = { error := e.code } := by
  have hb := decodeHeader_bounds bytes header offset hh
  have hn : ((bytes.drop offset).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  simp [decodeRawResult, decodeRaw, hh, hl, hn, hs, Except.mapError, Except.bind, Bind.bind]

/-- List descriptor sizes/counts and every absolute offset are bounded by the
borrowed input, including when it has an ignored outside suffix. -/
theorem raw_list_bounds (bytes : List UInt8) (header : Header) (offset : Nat)
    (spans : List (Nat × Nat))
    (hh : decodeHeader bytes = .ok (header, offset))
    (hs : rawItemSpans header.payloadLength offset
      ((bytes.drop offset).take header.payloadLength) = .ok spans) :
    (spans.map Prod.snd).sum = header.payloadLength ∧
      spans.length ≤ header.payloadLength ∧
      ∀ span ∈ spans, 0 < span.2 ∧ offset ≤ span.1 ∧
        span.1 + span.2 ≤ bytes.length := by
  have hb := decodeHeader_bounds bytes header offset hh
  have hn : ((bytes.drop offset).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  have ht := spans_shape header.payloadLength offset _ spans hs
  rw [hn] at ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro span hm
  obtain ⟨hpos, hlo, hhi⟩ := ht.2.2 span hm
  exact ⟨hpos, hlo, by omega⟩

/-- Pointer subtraction in the wrapper's ItemSpan mapping computes the pure
offset exactly, for each descriptor justified by the shallow partition. -/
theorem span_pointer_sub (input : BitVec 64) (n : Nat) (span : Nat × Nat)
    (hrange : input.toNat + n ≤ 2^64)
    (hspan : 0 < span.2 ∧ span.1 + span.2 ≤ n) :
    (input + BitVec.ofNat 64 span.1).toNat = input.toNat + span.1 ∧
      (input + BitVec.ofNat 64 span.1 - input).toNat = span.1 := by
  have hp := input.isLt
  constructor <;> bv_arith

theorem raw_emptyList (tail : List UInt8) :
    decodeRawResult (192 :: tail) = { kind := 1, consumed := 1 } := by
  simp [decodeRawResult, decodeRaw, decodeHeader, explicitHeader, rawItemSpans,
    Except.mapError, Except.bind, Bind.bind]

end CaseStudies.AlloyRlp.Proofs.Raw
