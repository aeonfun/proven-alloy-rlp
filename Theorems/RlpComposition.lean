module

public import CaseStudies.AlloyRlp.Theorems.RlpNew
public import CaseStudies.AlloyRlp.Theorems.RlpNext
public import CaseStudies.AlloyRlp.Theorems.RoundTrip
import CaseStudies.AlloyRlp.Proofs.RlpNewModel

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 ProofLib

/-- The payload returned by new is exactly a bounded slice of the original
buffer. This derives its origin, rather than assuming cursor provenance. -/
theorem rlpNew_payload_slice (bytes payload : List UInt8) (consumed : Nat)
    (hnew : rlpNew bytes = .ok (payload, consumed)) :
    payload.length ≤ consumed ∧ consumed ≤ bytes.length ∧
      (bytes.drop (consumed - payload.length)).take payload.length = payload := by
  unfold rlpNew decodeBytesList decodeBytes at hnew
  cases hd : decodeHeader bytes with
  | error e => simp [hd, Except.mapError, Except.bind, Bind.bind] at hnew
  | ok result =>
    rcases result with ⟨h, off⟩
    have hb := Proofs.decodeHeader_bounds bytes h off hd
    cases h with
    | mk flag size =>
      cases flag <;> simp_all [Except.mapError, Except.bind, Bind.bind]
      rcases hnew with ⟨rfl, rfl⟩
      have hsize : ((bytes.drop off).take size).length = size := by
        simp only [List.length_take, List.length_drop]; omega
      rw [hsize]
      simp

/-- Split and recover the entire original read-only input across get_next.
Only the selected payload is granted to that call, never the outside suffix. -/
theorem rlpNew_input_frame (p : BitVec 64) (bytes payload : List UInt8) (consumed : Nat)
    (hnew : rlpNew bytes = .ok (payload, consumed)) :
    inputBytes p bytes =
      inputBytes p (bytes.take (consumed - payload.length)) ∗
      inputBytes (p + BitVec.ofNat 64 (consumed - payload.length)) payload ∗
      inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) := by
  obtain ⟨hp, hc, hs⟩ := rlpNew_payload_slice bytes payload consumed hnew
  have hsplit : bytes = bytes.take (consumed - payload.length) ++
      (payload ++ bytes.drop consumed) := by
    conv => lhs; rw [← List.take_append_drop (consumed - payload.length) bytes]
    rw [← List.take_append_drop payload.length (bytes.drop (consumed - payload.length)),
      hs, List.drop_drop]
    congr 2
    congr 1
    omega
  conv => lhs; rw [hsplit]
  simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map,
    List.length_take, Nat.min_eq_left (show consumed - payload.length ≤ bytes.length by omega)]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show consumed - payload.length + payload.length = consumed by omega]

/-- New's success record is accepted at its stored pointer, without changing
the original `input` base. Even an empty list ending at 2^64 is included. -/
theorem rlpNew_cursor_record (input : Nat) (bytes payload initial : List UInt8)
    (consumed : Nat) (hnew : rlpNew bytes = .ok (payload, consumed)) :
    rlpNewResult input bytes initial =
      (0, rlpCursorRecord
        (BitVec.ofNat 64 (input + consumed - payload.length)).toNat payload.length) := by
  have hw (n : Nat) : wordLE (BitVec.ofNat 64 n).toNat = wordLE n := by
    have hm : (wordLE (BitVec.ofNat 64 n).toNat).map UInt8.toBitVec =
        (wordLE n).map UInt8.toBitVec := by
      simp only [Proofs.wordLE_bytes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (List.map_inj_right (fun a b h => UInt8.toBitVec_inj.mp h)).mp hm
  simp only [rlpNewResult, hnew, rlpCursorRecord, hw]

/-- The stored pointer and length satisfy next's readable-range bounds.
Modulo conversion is essential for an empty payload ending at 2^64. -/
theorem rlpNew_cursor_readable (p : BitVec 64) (bytes payload : List UInt8)
    (consumed : Nat) (hnew : rlpNew bytes = .ok (payload, consumed))
    (hlen : bytes.length < 2^63) (hfit : p.toNat + bytes.length ≤ 2^64) :
    payload.length < 2^63 ∧
      (BitVec.ofNat 64 (p.toNat + consumed - payload.length)).toNat +
        payload.length ≤ 2^64 := by
  obtain ⟨hp, hc, _⟩ := rlpNew_payload_slice bytes payload consumed hnew
  constructor
  · omega
  · by_cases hz : payload.length = 0
    · have := (BitVec.ofNat 64 (p.toNat + consumed - payload.length)).isLt
      omega
    · have hb : p.toNat + consumed - payload.length < 2^64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      omega

/-- New supplies the very same pointer/length record and readable slice
required by next, while the original input base stays p. The remaining
preconditions of next concern only its registers and disjoint writable
cursor/output/scratch, not the bytes or their provenance. -/
theorem rlpNew_cursor_borrow (p : BitVec 64) (bytes payload initial : List UInt8)
    (consumed : Nat) (hnew : rlpNew bytes = .ok (payload, consumed))
    (hlen : bytes.length < 2^63) (hfit : p.toNat + bytes.length ≤ 2^64) :
    let q := p + BitVec.ofNat 64 (consumed - payload.length)
    rlpNewResult p.toNat bytes initial = (0, rlpCursorRecord q.toNat payload.length) ∧
    payload.length < 2^63 ∧ q.toNat + payload.length ≤ 2^64 ∧
    inputBytes p bytes =
      inputBytes p (bytes.take (consumed - payload.length)) ∗
      inputBytes q payload ∗ inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) := by
  have hp := (rlpNew_payload_slice bytes payload consumed hnew).1
  have hq : BitVec.ofNat 64 (p.toNat + consumed - payload.length) =
      p + BitVec.ofNat 64 (consumed - payload.length) := by
    rw [Nat.add_sub_assoc hp, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr := rlpNew_cursor_record p.toNat bytes payload initial consumed hnew
  have hb := rlpNew_cursor_readable p bytes payload consumed hnew hlen hfit
  rw [hq] at hr hb
  exact ⟨hr, hb.1, hb.2, rlpNew_input_frame p bytes payload consumed hnew⟩

/-- Pure composition from Appendix B: after selecting an outer list whose
first item is the canonical encoding of value, decode that item and leave
exactly the rest of the payload. No restriction is placed on later items or
bytes outside the outer list, and no machine-code theorem is assumed. -/
theorem rlpNew_getNext_first (bytes rest initial : List UInt8)
    (value : Fin (2^64)) (input consumed : Nat)
    (hnew : rlpNew bytes = .ok (encodeU64 value.val ++ rest, consumed)) :
    let payload := encodeU64 value.val ++ rest
    let pointer := input + consumed - payload.length
    rlpNewResult input bytes initial = (0, rlpCursorRecord pointer payload.length) ∧
    rlpNewThenNextU64 bytes = .ok (some value.val, (encodeU64 value.val).length) ∧
    rlpNextFields payload = (value.val, 1, (encodeU64 value.val).length, 0) ∧
    rlpCursorRecord (pointer + rlpNextAdvance payload) (rlpNextRemaining payload).length =
      rlpCursorRecord (pointer + (encodeU64 value.val).length) rest.length ∧
    rlpNextRemaining payload = rest := by
  have hd := u64DecodePrefix value rest
  have hne : encodeU64 value.val ++ rest ≠ [] := by
    intro he
    rw [he] at hd
    simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind] at hd
  simp [rlpNewResult, hnew, rlpNewThenNextU64, rlpNextU64, hne, hd,
    rlpNextFields, rlpNextAdvance, rlpNextRemaining, Except.map]

/-- Errors remain transactional for every pointer, not only cursors from new. -/
theorem rlpNext_error_cursor (pointer : Nat) (payload : List UInt8) (e : DecodeError)
    (he : rlpNextU64 payload = .error e) :
    rlpNextFields payload = (0, 0, 0, e.code) ∧
      rlpCursorRecord (pointer + rlpNextAdvance payload) (rlpNextRemaining payload).length =
        rlpCursorRecord pointer payload.length := by
  simp [rlpNextFields, rlpNextAdvance, rlpNextRemaining, he]

end CaseStudies.AlloyRlp
