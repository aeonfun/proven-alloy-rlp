module

import CaseStudies.AlloyRlp.Theorems.RlpComposition

namespace CaseStudies.AlloyRlp

-- The original buffer base can remain unchanged after new. In particular,
-- pointer=base+headerBytes is not forced to equal base.
example (mpl : Arm64.Obj.MultiPlacement) (payload initial : List UInt8)
    (m : CursorCallMemory) (s : Arm64.State) (base : BitVec 64) :
    (rlpNextSpec mpl payload initial).pre { m with input := base } s =
      (rlpNextSpec mpl payload initial).pre m s := rfl

example (initial : List UInt8) :
    alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
      (fun mpl => rlpNextSpec mpl [0x82, 1, 0] initial) :=
  rlpGetNextU64_correct _ _

-- New's stored pointer names precisely the borrowed payload, with the
-- original header and outside suffix retained as a read-only frame.
example (p : BitVec 64) (bytes payload initial : List UInt8) (n : Nat)
    (hn : rlpNew bytes = .ok (payload, n)) (hlen : bytes.length < 2^63)
    (hfit : p.toNat + bytes.length ≤ 2^64) :
    rlpNewResult p.toNat bytes initial =
      (0, rlpCursorRecord (p + BitVec.ofNat 64 (n - payload.length)).toNat payload.length) :=
  (rlpNew_cursor_borrow p bytes payload initial n hn hlen hfit).1

-- Generic canonical first item, arbitrary malformed later items and suffix.
example (bytes rest initial : List UInt8) (value : Fin (2^64)) (base n : Nat)
    (hnew : rlpNew bytes = .ok (encodeU64 value.val ++ rest, n)) :
    rlpNewThenNextU64 bytes = .ok (some value.val, (encodeU64 value.val).length) :=
  (rlpNew_getNext_first bytes rest initial value base n hnew).2.1

example : rlpNewThenNextU64 [0xca, 0x88, 255, 255, 255, 255, 255, 255, 255, 255, 0xff, 1] =
    .ok (some (2^64 - 1), 9) := by decide
example : rlpNewThenNextU64 [0xc1, 0xc0, 1] = .error .unexpectedList := by decide
example : rlpNewThenNextU64 [0xca, 0x89, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    .error .overflow := by decide
example : rlpNewThenNextU64 [0xc2, 0xb8, 1] =
    .error (.header .nonCanonicalSize) := by decide

end CaseStudies.AlloyRlp
