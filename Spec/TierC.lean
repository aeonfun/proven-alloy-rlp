module

public import CaseStudies.AlloyRlp.Spec.Encode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-!
Reviewed non-heap Tier C models. Wire values reuse the independent Appendix B
definitions: a nonzero integer is a positive canonical u64, a string is its
exact UTF-8 bytes, and iterator encoding is a list of complete item encodings.
No allocation, machine arithmetic, or Rust cursor representation occurs here.
Error policy beyond Appendix B: integer overflow precedes a leading-zero
error for an oversized payload (inherited from decodeUInt). Error 5 is
unreachable for at most eight length digits, proved by
Proofs.decodeHeader_not_big; code 10 (ListLengthMismatch) is not emitted by
these header/scalar cursor exports.
-/

inductive NonZeroError where
  | decode (error : DecodeError)
  | zeroInteger
  deriving DecidableEq, Repr

def NonZeroError.code : NonZeroError → Nat
  | .decode e => e.code
  | .zeroInteger => 13

def decodeNonZeroU64 (bytes : List UInt8) : Except NonZeroError (Nat × Nat) := do
  let (value, consumed) ← (decodeU64 bytes).mapError NonZeroError.decode
  if value = 0 then .error .zeroInteger else .ok (value, consumed)

def nonZeroFields (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  match decodeNonZeroU64 bytes with
  | .ok (value, consumed) => (value, 0, consumed, 0)
  | .error e => (0, 0, 0, e.code)

/-- Shared encoder failure sentinel. Invalid raw adapters have no RLP encoding:
zero cannot construct NonZeroU64, and invalid UTF-8 cannot construct str.
The same usize::MAX also means insufficient output capacity; both failures
leave the buffer unchanged. Callers need input-validity knowledge to distinguish them. -/
def tierCFailure : Nat := 2^64 - 1

def encodeNonZeroU64Into (value : Nat) (initial : List UInt8) : Nat × List UInt8 :=
  if value = 0 then (tierCFailure, initial)
  else encodeInto (encodeU64 value) initial

def nonZeroU64Length (value : Nat) : Nat :=
  if value = 0 then tierCFailure else u64Length value

/-- Valid str has precisely the byte-string wire encoding, with no
normalization, scalar-count prefix, NUL terminator, or replacement characters. -/
def encodeStrInto (bytes initial : List UInt8) : Nat × List UInt8 :=
  if Utf8Valid bytes then encodeInto (encodeBytes bytes) initial
  else (tierCFailure, initial)

def strLength (bytes : List UInt8) : Nat :=
  if Utf8Valid bytes then bytesLength bytes else tierCFailure

/-- The fixed-size helper's ArrayVec is inline, not a heap allocation.
The caller-buffer adapter copies only the initialized canonical encoding. -/
def encodeFixedSizeU64Into (value : Nat) (initial : List UInt8) : Nat × List UInt8 :=
  encodeInto (encodeU64 value) initial

/-- A slice iterator yields all u64s in order, including duplicates and zero.
Its cloned length pass does not consume items from the encoding pass. -/
def encodeIterU64Into (values : List Nat) (initial : List UInt8) : Nat × List UInt8 :=
  encodeInto (encodeListU64 values) initial

/-- Select only the first outer list's payload. Its contents are opaque until
get_next is called; trailing bytes OUTSIDE that list are never iterator items. -/
def rlpNew (bytes : List UInt8) : DecodeResult (List UInt8) := decodeBytesList bytes

/-- One step over the CURRENT REMAINING payload, not a new outer RLP list.
An empty payload means None, distinct from Some 0. A successful u64 consumes
exactly one item and permits further items; malformed remaining bytes fail.
The wrapper commits cursor advancement on success only, including None. -/
def rlpNextU64 (payload : List UInt8) : DecodeResult (Option Nat) :=
  if payload = [] then .ok (none, 0)
  else (decodeU64 payload).map fun (value, consumed) => (some value, consumed)

def rlpNextFields (payload : List UInt8) : Nat × Nat × Nat × Nat :=
  match rlpNextU64 payload with
  | .ok (some value, consumed) => (value, 1, consumed, 0)
  | .ok (none, _) => (0, 0, 0, 0)
  | .error e => (0, 0, 0, e.code)

/-- Only successful steps change state. Errors are transactional at the
wrapper boundary, even if upstream changed its temporary Rust cursor. -/
def rlpNextAdvance (payload : List UInt8) : Nat :=
  match rlpNextU64 payload with
  | .ok (_, consumed) => consumed
  | .error _ => 0

def rlpNextRemaining (payload : List UInt8) : List UInt8 :=
  payload.drop (rlpNextAdvance payload)

/-- Select the first outer list, then decode only its first item. List bounds
come from Appendix B's outer payload length, never the whole input suffix. -/
def rlpNewThenNextU64 (bytes : List UInt8) : DecodeResult (Option Nat) :=
  match rlpNew bytes with
  | .error e => .error e
  | .ok (payload, _) => rlpNextU64 payload

end CaseStudies.AlloyRlp
