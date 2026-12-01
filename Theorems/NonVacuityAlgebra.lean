module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityAlgebra

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs; each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

theorem bytesRoundTrip_nonvacuous :
    ([0, 0xaa, 0xff] : List UInt8).length < 2^64 ∧
    decodeExact (decodeBytes false) (encodeBytes [0, 0xaa, 0xff]) =
      .ok ([0, 0xaa, 0xff], (encodeBytes [0, 0xaa, 0xff]).length) :=
  CaseStudies.AlloyRlp.Witnesses.bytesRoundTrip_nonvacuous

theorem u64RoundTrip_nonvacuous :
    ∃ n : Fin (2^64), n.val = 128 ∧
      decodeExactU64 (encodeU64 n.val) = .ok (n.val, (encodeU64 n.val).length) :=
  CaseStudies.AlloyRlp.Witnesses.u64RoundTrip_nonvacuous

theorem u64DecodePrefix_nonvacuous :
    ∃ n : Fin (2^64), n.val = 128 ∧
      decodeU64 (encodeU64 n.val ++ [0xc0]) = .ok (n.val, (encodeU64 n.val).length) :=
  CaseStudies.AlloyRlp.Witnesses.u64DecodePrefix_nonvacuous

theorem rlpNew_payload_slice_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    ([1, 2] : List UInt8).length ≤ 3 ∧ 3 ≤ ([0xc2, 1, 2] : List UInt8).length ∧
      (([0xc2, 1, 2] : List UInt8).drop (3 - ([1, 2] : List UInt8).length)).take ([1, 2] : List UInt8).length = ([1, 2] : List UInt8)) :=
  CaseStudies.AlloyRlp.Witnesses.rlpNew_payload_slice_nonvacuous

theorem rlpNew_input_frame_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    inputBytes 0x3001000#64 ([0xc2, 1, 2] : List UInt8) =
      inputBytes 0x3001000#64 (([0xc2, 1, 2] : List UInt8).take (3 - ([1, 2] : List UInt8).length)) ∗
      inputBytes (0x3001000#64 + BitVec.ofNat 64 (3 - ([1, 2] : List UInt8).length)) ([1, 2] : List UInt8) ∗
      inputBytes (0x3001000#64 + BitVec.ofNat 64 3) (([0xc2, 1, 2] : List UInt8).drop 3)) :=
  CaseStudies.AlloyRlp.Witnesses.rlpNew_input_frame_nonvacuous

theorem rlpNew_cursor_record_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (    rlpNewResult 0x3001000 ([0xc2, 1, 2] : List UInt8) (List.replicate 16 (0 : UInt8)) =
      (0, rlpCursorRecord
        (BitVec.ofNat 64 (0x3001000 + 3 - ([1, 2] : List UInt8).length)).toNat ([1, 2] : List UInt8).length)) :=
  CaseStudies.AlloyRlp.Witnesses.rlpNew_cursor_record_nonvacuous

theorem rlpNew_cursor_readable_nonvacuous :
    (rlpNew ([0xc2, 1, 2] : List UInt8) = .ok ([1, 2], 3)) ∧
    (([0xc2, 1, 2] : List UInt8).length < 2^63) ∧
    ((0x3001000#64).toNat + ([0xc2, 1, 2] : List UInt8).length ≤ 2^64) ∧
    (    ([1, 2] : List UInt8).length < 2^63 ∧
      (BitVec.ofNat 64 ((0x3001000#64).toNat + 3 - ([1, 2] : List UInt8).length)).toNat +
        ([1, 2] : List UInt8).length ≤ 2^64) :=
  CaseStudies.AlloyRlp.Witnesses.rlpNew_cursor_readable_nonvacuous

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
  CaseStudies.AlloyRlp.Witnesses.rlpNew_cursor_borrow_nonvacuous

theorem rlpNew_getNext_first_nonvacuous :
    rlpNew [0xc2, 1, 2] = .ok (encodeU64 1 ++ [2], 3) ∧
    rlpNewResult 0x3001000 [0xc2, 1, 2] (List.replicate 16 0) =
      (0, rlpCursorRecord 0x3001001 2) ∧
    rlpNewThenNextU64 [0xc2, 1, 2] = .ok (some 1, 1) ∧
    rlpNextFields [1, 2] = (1, 1, 1, 0) ∧
    rlpCursorRecord (0x3001001 + rlpNextAdvance [1, 2]) (rlpNextRemaining [1, 2]).length =
      rlpCursorRecord 0x3001002 1 ∧ rlpNextRemaining [1, 2] = [2] :=
  CaseStudies.AlloyRlp.Witnesses.rlpNew_getNext_first_nonvacuous

theorem rlpNext_error_cursor_nonvacuous :
    (rlpNextU64 ([0] : List UInt8) = .error (DecodeError.header .leadingZero)) ∧
    (    rlpNextFields ([0] : List UInt8) = (0, 0, 0, (DecodeError.header .leadingZero).code) ∧
      rlpCursorRecord (0x3001001 + rlpNextAdvance ([0] : List UInt8)) (rlpNextRemaining ([0] : List UInt8)).length =
        rlpCursorRecord 0x3001001 ([0] : List UInt8).length) :=
  CaseStudies.AlloyRlp.Witnesses.rlpNext_error_cursor_nonvacuous

end CaseStudies.AlloyRlp
