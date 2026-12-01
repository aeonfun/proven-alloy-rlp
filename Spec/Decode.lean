module

public import CaseStudies.AlloyRlp.Spec.Top

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Header failures retain the trial's independent five-prefix-class model.
Typed failures are distinct from malformed RLP. -/
inductive DecodeError where
  | header (error : RlpError)
  | overflow
  | unexpectedLength
  | unexpectedString
  | unexpectedList
  | invalidUtf8
  | invalidBool
  deriving DecidableEq, Repr

def DecodeError.code : DecodeError → Nat
  | .header e => e.code
  | .overflow => 6
  | .unexpectedLength => 7
  | .unexpectedString => 8
  | .unexpectedList => 9
  | .invalidUtf8 => 11
  | .invalidBool => 12

/-- A successful decoder returns the value and TOTAL consumed bytes, allowing a
suffix unless `decodeExact` is requested. Failed wrappers expose no cursor. -/
abbrev DecodeResult (α : Type) := Except DecodeError (α × Nat)

/-- Extract an outer string/list payload. List contents are deliberately opaque,
as documented for Header::decode_bytes; this is not recursive RLP validation. -/
def decodeBytes (isList : Bool) (bytes : List UInt8) : Except DecodeError (List UInt8 × Nat) := do
  let (h, offset) ← (decodeHeader bytes).mapError DecodeError.header
  if h.list != isList then
    .error (if isList then .unexpectedString else .unexpectedList)
  else .ok ((bytes.drop offset).take h.payloadLength, offset + h.payloadLength)

def decodeBytesString := decodeBytes false
def decodeBytesList := decodeBytes true

def continuation (b : UInt8) : Bool := 128 ≤ b.toNat && b.toNat ≤ 191

/-- UTF-8 scalar-value grammar (RFC 3629, Unicode Table 3-7).
Excludes overlong encodings, surrogate code points, values above U+10FFFF,
isolated continuation bytes, illegal lead bytes, and truncated sequences.
NUL, noncharacters, and a BOM are valid scalar values. No Rust/Lean string
decoder or replacement-character conversion is used. -/
def utf8Valid : List UInt8 → Bool
  | [] => true
  | a :: rest =>
    let x := a.toNat
    if x < 128 then utf8Valid rest
    else if 194 ≤ x && x ≤ 223 then
      match rest with
      | b :: tail => continuation b && utf8Valid tail
      | _ => false
    else if 224 ≤ x && x ≤ 239 then
      match rest with
      | b :: c :: tail =>
        let y := b.toNat
        continuation b && continuation c &&
          (x != 224 || 160 ≤ y) && (x != 237 || y ≤ 159) && utf8Valid tail
      | _ => false
    else if 240 ≤ x && x ≤ 244 then
      match rest with
      | b :: c :: d :: tail =>
        let y := b.toNat
        continuation b && continuation c && continuation d &&
          (x != 240 || 144 ≤ y) && (x != 244 || y ≤ 143) && utf8Valid tail
      | _ => false
    else false

/-- Requested Lean UTF-8 validity predicate. -/
def Utf8Valid (bytes : List UInt8) : Prop := utf8Valid bytes = true

instance (bytes : List UInt8) : Decidable (Utf8Valid bytes) :=
  inferInstanceAs (Decidable (utf8Valid bytes = true))

/-- The string result is represented by its exact UTF-8 bytes, not lossy text. -/
def decodeStr (bytes : List UInt8) : Except DecodeError (List UInt8 × Nat) := do
  let (payload, consumed) ← decodeBytes false bytes
  if Utf8Valid payload then .ok (payload, consumed) else .error .invalidUtf8

/-- Canonical unsigned integer: empty payload means zero; nonempty big-endian
payloads have no leading zero and fit the chosen byte width. The entire RLP
item must be present before a typed overflow is reported. -/
def decodeUInt (width : Nat) (bytes : List UInt8) : Except DecodeError (Nat × Nat) := do
  let (payload, consumed) ← decodeBytes false bytes
  if width < payload.length then .error .overflow
  else if payload.head? = some 0 then .error (.header .leadingZero)
  else .ok (bigEndian payload, consumed)

def decodeU8 := decodeUInt 1
def decodeU16 := decodeUInt 2
def decodeU32 := decodeUInt 4
def decodeU64 := decodeUInt 8
def decodeU128 := decodeUInt 16

/-- Exactly the RLP integers 0 and 1, hence only 0x80 and 0x01 are accepted.
This does not accept the literal zero byte or an explicit 0x81 0x01. -/
def decodeBool (bytes : List UInt8) : Except DecodeError (Bool × Nat) := do
  let (n, consumed) ← decodeU8 bytes
  if n = 0 then .ok (false, consumed)
  else if n = 1 then .ok (true, consumed)
  else .error .invalidBool

def decodeArray (size : Nat) (bytes : List UInt8) : Except DecodeError (List UInt8 × Nat) := do
  let (payload, consumed) ← decodeBytes false bytes
  if payload.length = size then .ok (payload, consumed)
  else .error .unexpectedLength

def decodeArray20 := decodeArray 20
def decodeArray32 := decodeArray 32

/-- Reject ALL trailing bytes, including a second valid item and garbage. -/
def decodeExact {α : Type} (decode : List UInt8 → DecodeResult α)
    (bytes : List UInt8) : Except DecodeError (α × Nat) := do
  let (value, consumed) ← decode bytes
  if consumed = bytes.length then .ok (value, consumed)
  else .error .unexpectedLength

def decodeExactU64 := decodeExact decodeU64
def decodeExactArray32 := decodeExact decodeArray32

/-- Wrapper result records: all fields other than error are zero on failure. -/
def sliceFields (result : DecodeResult (List UInt8)) : Nat × Nat × Nat × Nat :=
  match result with
  | .ok (payload, consumed) => (consumed - payload.length, payload.length, consumed, 0)
  | .error e => (0, 0, 0, e.code)

def scalarFields (result : DecodeResult Nat) : Nat × Nat × Nat × Nat :=
  match result with
  | .ok (value, consumed) => (value % 2^64, value / 2^64, consumed, 0)
  | .error e => (0, 0, 0, e.code)

def boolFields (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  scalarFields ((decodeBool bytes).map fun (b, n) => (if b then 1 else 0, n))

/-- Array20 uses the same 48-byte record as Array32, with 12 zero suffix bytes. -/
def arrayFields (result : DecodeResult (List UInt8)) : List UInt8 × Nat × Nat :=
  match result with
  | .ok (value, consumed) => (value ++ List.replicate (32 - value.length) 0, consumed, 0)
  | .error e => (List.replicate 32 0, 0, e.code)

end CaseStudies.AlloyRlp
