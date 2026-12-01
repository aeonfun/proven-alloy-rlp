module

public import CaseStudies.AlloyRlp.Spec.Decode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Minimal base-256, most-significant byte first. Zero has no digits.
This is positional arithmetic, not a translation of a machine integer loop. -/
def minimalBE (n : Nat) : List UInt8 :=
  if n = 0 then []
  else ((List.range (n.log2 / 8 + 1)).reverse).map
    (fun i => UInt8.ofNat (n / 256^i % 256))

/-- Header-only encoding for a representable AArch64 payload length (< 2^64).
Unlike a complete byte-string encoding, it always emits a prefix, including
0x81 for a one-byte string. It does not inspect or supply a payload. -/
def encodeHeader (h : Header) : List UInt8 :=
  let shortBase := if h.list then 192 else 128
  if h.payloadLength < 56 then [UInt8.ofNat (shortBase + h.payloadLength)]
  else
    let digits := minimalBE h.payloadLength
    UInt8.ofNat (shortBase + 55 + digits.length) :: digits

def headerLength (h : Header) : Nat := (encodeHeader h).length

/-- Yellow Paper Appendix B string rule. Byte strings are NOT lists of integers.
Domain: bytes.length < 2^64 (the RLP length limit). -/
def encodeBytes (bytes : List UInt8) : List UInt8 :=
  match bytes with
  | [b] => if b.toNat < 128 then [b] else [129, b]
  | _ => encodeHeader ⟨false, bytes.length⟩ ++ bytes

def bytesLength (bytes : List UInt8) : Nat := (encodeBytes bytes).length

def encodeBool (value : Bool) : List UInt8 := if value then [1] else [128]
def boolLength (value : Bool) : Nat := (encodeBool value).length

/-- Integer encoding is string encoding of the unique minimal big-endian digits.
In particular zero encodes as 0x80, and 128 encodes as 0x81 0x80. -/
def encodeUInt (value : Nat) : List UInt8 := encodeBytes (minimalBE value)

/-- Concrete unsigned export domains are enforced in the ABI contracts. -/
def encodeU64 := encodeUInt
def encodeU128 := encodeUInt
def u64Length (value : Nat) : Nat := (encodeU64 value).length
def u128Length (value : Nat) : Nat := (encodeU128 value).length

/-- The ABI supplies exactly 32 bytes; the model keeps bytes as a list. -/
def encodeArray32 := encodeBytes
def array32Length (value : List UInt8) : Nat := (encodeArray32 value).length

/-- A list header describes the concatenation of the FULL encodings of items,
not the number of items nor the sum of their integer byte widths.
The ABI supplies u64 values, and its valid Rust slice bound ensures no usize
overflow in the sum. -/
def encodeListU64 (values : List Nat) : List UInt8 :=
  let payload := (values.map encodeU64).flatten
  encodeHeader ⟨true, payload.length⟩ ++ payload

def listLengthU64 (values : List Nat) : Nat := (encodeListU64 values).length

/-- Checked caller-buffer adapter. A short buffer stays byte-for-byte unchanged;
a successful call overwrites precisely the encoded prefix and keeps the suffix.
The sentinel is the AArch64 usize maximum, not an RLP/library error code. -/
def encodeInto (encoded initial : List UInt8) : Nat × List UInt8 :=
  if encoded.length ≤ initial.length then
    (encoded.length, encoded ++ initial.drop encoded.length)
  else (2^64 - 1, initial)

/-- Universal spec-level round trip, proved by `u64RoundTrip` in Theorems/RoundTrip. -/
def U64RoundTrip : Prop :=
  ∀ n : Fin (2^64), decodeExactU64 (encodeU64 n.val) =
    .ok (n.val, (encodeU64 n.val).length)

/-- Byte strings include NUL and arbitrary non-UTF-8 data. The length bound is
the RLP format's domain, not a restriction to ASCII or to machine test fixtures.
Proved by `bytesRoundTrip` in Theorems/RoundTrip. -/
def BytesRoundTrip : Prop :=
  ∀ bytes : List UInt8, bytes.length < 2^64 →
    decodeExact (decodeBytes false) (encodeBytes bytes) =
      .ok (bytes, (encodeBytes bytes).length)

end CaseStudies.AlloyRlp
