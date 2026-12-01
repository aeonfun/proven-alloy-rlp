module

public import CaseStudies.AlloyRlp.Theorems.RoundTrip
public import CaseStudies.AlloyRlp.Theorems.RlpComposition

/-! The algebraic public lemmas have no machine-state premises. These
certificates supply concrete values for every binder and prove all their
logical premises together before instantiating the original theorem. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Witnesses
open Arm64
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem bytesRoundTrip_nonvacuous :
    ([0, 0xaa, 0xff] : List UInt8).length < 2^64 ∧
    decodeExact (decodeBytes false) (encodeBytes [0, 0xaa, 0xff]) =
      .ok ([0, 0xaa, 0xff], (encodeBytes [0, 0xaa, 0xff]).length) :=
  ⟨by decide +kernel, bytesRoundTrip _ (by decide +kernel)⟩

theorem u64RoundTrip_nonvacuous :
    ∃ n : Fin (2^64), n.val = 128 ∧
      decodeExactU64 (encodeU64 n.val) = .ok (n.val, (encodeU64 n.val).length) :=
  ⟨⟨128, by decide +kernel⟩, rfl, u64RoundTrip _⟩

theorem u64DecodePrefix_nonvacuous :
    ∃ n : Fin (2^64), n.val = 128 ∧
      decodeU64 (encodeU64 n.val ++ [0xc0]) = .ok (n.val, (encodeU64 n.val).length) :=
  ⟨⟨128, by decide +kernel⟩, rfl, u64DecodePrefix _ _⟩

theorem rlpNew_payload_slice_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    ([1, 2] : List UInt8).length ≤ 3 ∧ 3 ≤ ([0xc2, 1, 2] : List UInt8).length ∧
      (([0xc2, 1, 2] : List UInt8).drop (3 - ([1, 2] : List UInt8).length)).take ([1, 2] : List UInt8).length = ([1, 2] : List UInt8)) :=
  ⟨by decide +kernel, rlpNew_payload_slice [0xc2, 1, 2] [1, 2] 3 (by decide +kernel)⟩

theorem rlpNew_input_frame_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    inputBytes 0x3001000#64 ([0xc2, 1, 2] : List UInt8) =
      inputBytes 0x3001000#64 (([0xc2, 1, 2] : List UInt8).take (3 - ([1, 2] : List UInt8).length)) ∗
      inputBytes (0x3001000#64 + BitVec.ofNat 64 (3 - ([1, 2] : List UInt8).length)) ([1, 2] : List UInt8) ∗
      inputBytes (0x3001000#64 + BitVec.ofNat 64 3) (([0xc2, 1, 2] : List UInt8).drop 3)) :=
  ⟨by decide +kernel, rlpNew_input_frame 0x3001000#64 [0xc2, 1, 2] [1, 2] 3 (by decide +kernel)⟩

theorem rlpNew_cursor_record_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    rlpNewResult 0x3001000 ([0xc2, 1, 2] : List UInt8) (List.replicate 16 (0 : UInt8)) =
      (0, rlpCursorRecord
        (BitVec.ofNat 64 (0x3001000 + 3 - ([1, 2] : List UInt8).length)).toNat ([1, 2] : List UInt8).length)) :=
  ⟨by decide +kernel, rlpNew_cursor_record 0x3001000 [0xc2, 1, 2] [1, 2] (List.replicate 16 0) 3 (by decide +kernel)⟩

theorem rlpNew_cursor_readable_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (([0xc2, 1, 2] : List UInt8).length < 2^63) ∧
    ((0x3001000#64).toNat + ([0xc2, 1, 2] : List UInt8).length ≤ 2^64) ∧
    (    ([1, 2] : List UInt8).length < 2^63 ∧
      (BitVec.ofNat 64 ((0x3001000#64).toNat + 3 - ([1, 2] : List UInt8).length)).toNat +
        ([1, 2] : List UInt8).length ≤ 2^64) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rlpNew_cursor_readable 0x3001000#64 [0xc2, 1, 2] [1, 2] 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem rlpNew_cursor_borrow_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (([0xc2, 1, 2] : List UInt8).length < 2^63) ∧
    ((0x3001000#64).toNat + ([0xc2, 1, 2] : List UInt8).length ≤ 2^64) ∧
    (    let q := 0x3001000#64 + BitVec.ofNat 64 (3 - ([1, 2] : List UInt8).length)
    rlpNewResult (0x3001000#64).toNat ([0xc2, 1, 2] : List UInt8) (List.replicate 16 (0 : UInt8)) = (0, rlpCursorRecord q.toNat ([1, 2] : List UInt8).length) ∧
    ([1, 2] : List UInt8).length < 2^63 ∧ q.toNat + ([1, 2] : List UInt8).length ≤ 2^64 ∧
    inputBytes 0x3001000#64 ([0xc2, 1, 2] : List UInt8) =
      inputBytes 0x3001000#64 (([0xc2, 1, 2] : List UInt8).take (3 - ([1, 2] : List UInt8).length)) ∗
      inputBytes q ([1, 2] : List UInt8) ∗ inputBytes (0x3001000#64 + BitVec.ofNat 64 3) (([0xc2, 1, 2] : List UInt8).drop 3)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rlpNew_cursor_borrow 0x3001000#64 [0xc2, 1, 2] [1, 2] (List.replicate 16 0) 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem rlpNew_getNext_first_nonvacuous :
    rlpNew [0xc2, 1, 2] = .ok (encodeU64 1 ++ [2], 3) ∧
    rlpNewResult 0x3001000 [0xc2, 1, 2] (List.replicate 16 0) =
      (0, rlpCursorRecord 0x3001001 2) ∧
    rlpNewThenNextU64 [0xc2, 1, 2] = .ok (some 1, 1) ∧
    rlpNextFields [1, 2] = (1, 1, 1, 0) ∧
    rlpCursorRecord (0x3001001 + rlpNextAdvance [1, 2]) (rlpNextRemaining [1, 2]).length =
      rlpCursorRecord 0x3001002 1 ∧ rlpNextRemaining [1, 2] = [2] := by
  refine ⟨by decide +kernel, ?_⟩
  exact rlpNew_getNext_first [0xc2, 1, 2] [2] (List.replicate 16 0)
    ⟨1, by decide +kernel⟩ 0x3001000 3 (by decide +kernel)

theorem rlpNext_error_cursor_nonvacuous :
    (rlpNextU64 ([0] : List UInt8) = .error (DecodeError.header .leadingZero)) ∧
    (    rlpNextFields ([0] : List UInt8) = (0, 0, 0, (DecodeError.header .leadingZero).code) ∧
      rlpCursorRecord (0x3001001 + rlpNextAdvance ([0] : List UInt8)) (rlpNextRemaining ([0] : List UInt8)).length =
        rlpCursorRecord 0x3001001 ([0] : List UInt8).length) :=
  ⟨by decide +kernel, rlpNext_error_cursor 0x3001001 [0] (DecodeError.header .leadingZero) (by decide +kernel)⟩

end CaseStudies.AlloyRlp.Witnesses
