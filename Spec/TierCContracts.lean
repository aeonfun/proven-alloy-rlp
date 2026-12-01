module

public import CaseStudies.AlloyRlp.Spec.ProcessState
public import CaseStudies.AlloyRlp.Spec.TierC
public import CaseStudies.AlloyRlp.Spec.Contracts
public import CaseStudies.AlloyRlp.Generated.AlloyRlpTierCPlacedObj

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64

/-!
Reviewed placement-generic contracts. The separate Tier C placed view
uses its own library data, no heap, and the same explicit 4096-byte stack
scratch as Tier A. All inputs are read-only; writable output/scratch and, for
get_next, the explicit 16-byte cursor are separated. subroutineOk supplies
total return, no faults, SP and callee-saved register preservation.
-/

/-- Pinned Rust 1.98.1 AArch64 cursor bytes, not a stable Rust/C ABI.
The machine-code theorems prove these exact loads/stores for the pinned
exports; no general Rust struct/slice layout axiom is assumed. -/
def rlpCursorRecord (pointer size : Nat) : List UInt8 :=
  wordLE pointer ++ wordLE size

def rlpNewResult (input : Nat) (bytes initial : List UInt8) : Nat × List UInt8 :=
  match rlpNew bytes with
  | .ok (payload, consumed) =>
    (0, rlpCursorRecord (input + consumed - payload.length) payload.length)
  | .error e => (e.code, initial)

/-- All-byte caller-buffer contract for the Tier C view. Result may depend on
the input address because successful rlp_new stores a borrowed payload pointer.
Only ABI shape/range/alignment requirements belong in extra, never decoder
success, valid UTF-8, positive values, or well-formed list contents. -/
def tierCCallSpec (mpl : Obj.MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64))
    (input initial : List UInt8) (result : CallMemory → Nat × List UInt8)
    (extra : Prop := True) (inputAlign outputAlign : Nat := 1) : Spec CallMemory where
  pre := fun m s =>
    ⌜(∀ rv ∈ args m, s.readReg64 rv.1 = rv.2) ∧
      s.sp = m.sp ∧ scratchBytes ≤ m.sp.toNat ∧
      m.input ≠ 0#64 ∧ m.output ≠ 0#64 ∧
      input.length < 2^63 ∧ initial.length < 2^63 ∧
      m.input.toNat + input.length ≤ 2^64 ∧
      m.output.toNat + initial.length ≤ 2^64 ∧
      m.input.toNat % inputAlign = 0 ∧ m.output.toNat % outputAlign = 0 ∧ extra⌝ ∗
    inputBytes m.input input ∗
    pointsToBytes m.output (initial.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    alloyRlpTierCMultiLib.dataInit mpl
  post := fun m s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (result m).1 ∧ NonHeapProcPreserved s0 sf⌝ ∗
    inputBytes m.input input ∗
    pointsToBytes m.output ((result m).2.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    alloyRlpTierCMultiLib.dataInit mpl

def RlpNewCorrect : Prop :=
  ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_new"
    (fun mpl => tierCCallSpec mpl (decoderArgs bytes) bytes initial
      (fun m => rlpNewResult m.input.toNat bytes initial) (initial.length = 16) 1 8)

structure CursorCallMemory extends CallMemory where
  cursor : BitVec 64
  /-- Address stored in the cursor, independent of the original input base. -/
  pointer : BitVec 64

/-- Any pointer/remaining-length record over readable bytes, including errors
and empty cursors, independent of the original buffer base `m.input`.
`m.pointer` is the word stored in the cursor; the live read-only borrow is
granted at that address, not at `m.input`. No provenance or well-formedness
premise is required. Empty borrows permit the wrapped one-past-end pointer.

For list iteration, the caller must supply exactly the remaining outer-list
payload, not its outside suffix. The rlp_new composition lemmas establish
that slice and split its ownership out of the original read-only buffer;
header, consumed prefix and outside suffix remain in the separating frame.
Every malformed-payload error and transactional cursor update is retained. -/
def rlpNextSpec (mpl : Obj.MultiPlacement) (payload initial : List UInt8) :
    Spec CursorCallMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.cursor ∧ s.readReg64 .x1 = m.output ∧
      s.sp = m.sp ∧ scratchBytes ≤ m.sp.toNat ∧
      m.cursor ≠ 0#64 ∧ m.output ≠ 0#64 ∧
      payload.length < 2^63 ∧ m.pointer.toNat + payload.length ≤ 2^64 ∧
      m.cursor.toNat + 16 ≤ 2^64 ∧ m.cursor.toNat % 8 = 0 ∧
      m.output.toNat + 32 ≤ 2^64 ∧ m.output.toNat % 8 = 0 ∧ initial.length = 32⌝ ∗
    inputBytes m.pointer payload ∗
    pointsToBytes m.cursor ((rlpCursorRecord m.pointer.toNat payload.length).map UInt8.toBitVec) ∗
    pointsToBytes m.output (initial.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    alloyRlpTierCMultiLib.dataInit mpl
  post := fun m s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (rlpNextFields payload).2.2.2 ∧ NonHeapProcPreserved s0 sf⌝ ∗
    inputBytes m.pointer payload ∗
    pointsToBytes m.cursor
      ((rlpCursorRecord (m.pointer.toNat + rlpNextAdvance payload)
        (rlpNextRemaining payload).length).map UInt8.toBitVec) ∗
    pointsToBytes m.output ((fourWords (rlpNextFields payload)).map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    alloyRlpTierCMultiLib.dataInit mpl

def RlpGetNextU64Correct : Prop :=
  ∀ payload initial, alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
    (fun mpl => rlpNextSpec mpl payload initial)

def DecodeNonZeroU64Correct : Prop :=
  ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_decode_nonzero_u64"
    (fun mpl => tierCCallSpec mpl (decoderArgs bytes) bytes initial
      (fun _ => ((nonZeroFields bytes).2.2.2, fourWords (nonZeroFields bytes)))
      (initial.length = 32) 1 8)

def EncodeNonZeroU64Correct : Prop :=
  ∀ (value : BitVec 64) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_nonzero_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeNonZeroU64Into value.toNat initial))

def LengthNonZeroU64Correct : Prop :=
  ∀ value : BitVec 64, alloyRlpTierCMultiLib.subroutineOk "rlp_length_nonzero_u64"
    (fun mpl => tierCCallSpec mpl (fun _ => [(.x0, value)])
      [] [] (fun _ => (nonZeroU64Length value.toNat, [])))

def EncodeStrCorrect : Prop :=
  ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_encode_str"
    (fun mpl => tierCCallSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
      bytes initial (fun _ => encodeStrInto bytes initial))

def LengthStrCorrect : Prop :=
  ∀ bytes, alloyRlpTierCMultiLib.subroutineOk "rlp_length_str"
    (fun mpl => tierCCallSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
      bytes [] (fun _ => (strLength bytes, [])))

def EncodeFixedSizeU64Correct : Prop :=
  ∀ (value : BitVec 64) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_fixed_size_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeFixedSizeU64Into value.toNat initial))

/-- The input byte bound prevents usize sum overflow: the machine proofs
Proofs.Iter.listEncode_fit and listEncode_fail derive payload <= 9*count
and payload + header < 2^64 from 8*count < 2^63. -/
def EncodeIterU64Correct : Prop :=
  ∀ (values : List (BitVec 64)) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_iter_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        (u64Slice values) initial (fun _ => encodeIterU64Into (values.map BitVec.toNat) initial)
        True 8)

end CaseStudies.AlloyRlp
