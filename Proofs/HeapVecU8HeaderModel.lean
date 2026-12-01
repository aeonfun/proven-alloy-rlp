module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- A canonical prefix cannot hide or change the next malformed child's error. -/
theorem heap_u8_items_prefix_error (values bad : List UInt8) (e : DecodeError)
    (hne : bad ≠ []) (he : decodeUInt 1 bad = .error e) :
    decodeUIntItems 1 (heapU8WireList values ++ bad).length
      (heapU8WireList values ++ bad) = .error e := by
  induction values with
  | nil =>
    cases bad with
    | nil => exact False.elim (hne rfl)
    | cons first tail =>
      rw [heapU8WireList_nil, List.nil_append, heap_items_cons]
      simp only [he, Except.bind, Bind.bind]
  | cons value values ih =>
    have hv := heapU8Wire_length value
    cases hw : heapU8Wire value with
    | nil => simp [hw] at hv
    | cons first tail =>
      rw [heapU8WireList_cons, List.append_assoc, hw, List.cons_append, heap_items_cons]
      have hd := heapU8Wire_decode value (heapU8WireList values ++ bad)
      rw [hw, List.cons_append] at hd
      simp only [hd, Except.bind, Bind.bind]
      have hdrop : (first :: (tail ++ (heapU8WireList values ++ bad))).drop
          (first :: tail).length = heapU8WireList values ++ bad := List.drop_left
      rw [hdrop, ih]

/-- The result stored by the successful machine path is exactly the reviewed
Vec<u8> result, including consumed bytes and its unrestricted outside suffix. -/
theorem heapVecU8_header_success_model (bytes values : List UInt8)
    (header : Header) (off : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values) :
    decodeVecU8Result bytes = ⟨values, values.length, off + header.payloadLength, 0⟩ := by
  have hr : (values.map UInt8.toNat).map UInt8.ofNat = values := by
    clear hp
    induction values with
    | nil => rfl
    | cons value values ih => simp only [List.map_cons, UInt8.ofNat_toNat, ih]
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList, decodeBytes,
    ho, hl, hp, heapU8WireList_decode, hr, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult]

/-- The cleared error record after arbitrary allocations/growths is the
reviewed model's exact error, with no partial values or consumed count. -/
theorem heapVecU8_header_error_model (bytes values : List UInt8)
    (child : UInt8) (tail : List UInt8) (e : DecodeError)
    (header : Header) (off : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values ++ child :: tail)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    decodeVecU8Result bytes = { error := e.code } := by
  have herr := heap_u8_items_prefix_error values (child :: tail) e (by simp) he
  simp only [List.length_append, List.length_cons] at herr
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList, decodeBytes,
    ho, hl, hp, herr, Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult]

/-- Every nonempty payload selects a proved machine path: canonical success,
a malformed first child before allocation, or a malformed later child after
a nonempty canonical prefix. This partition assumes no decoding success. -/
theorem heap_u8_nonempty_payload_cases (bytes : List UInt8) (hne : bytes ≠ []) :
    (∃ values : List UInt8, values ≠ [] ∧ bytes = heapU8WireList values) ∨
    (∃ (child : UInt8) (tail : List UInt8) (e : DecodeError),
      bytes = child :: tail ∧ decodeUInt 1 (child :: tail) = .error e) ∨
    (∃ (values : List UInt8) (child : UInt8) (tail : List UInt8) (e : DecodeError),
      values ≠ [] ∧ bytes = heapU8WireList values ++ child :: tail ∧
      decodeUInt 1 (child :: tail) = .error e) := by
  cases hd : decodeUIntItems 1 bytes.length bytes with
  | ok result =>
    obtain ⟨values, _, hwire⟩ := heap_u8_items_success_wire bytes.length bytes result hd
    refine Or.inl ⟨values, ?_, hwire⟩
    intro hz
    subst values
    exact hne hwire
  | error e =>
    obtain ⟨values, bad, hbytes, hbad, herr⟩ :=
      heap_u8_items_error_prefix bytes.length bytes e (Nat.le_refl _) hd
    cases bad with
    | nil => exact False.elim (hbad rfl)
    | cons child tail =>
      by_cases hv : values = []
      · subst values
        exact Or.inr (Or.inl ⟨child, tail, e, hbytes, herr⟩)
      · exact Or.inr (Or.inr ⟨values, child, tail, e, hv, hbytes, herr⟩)

end CaseStudies.AlloyRlp.Proofs
