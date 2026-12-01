module

public import CaseStudies.AlloyRlp.Spec.Heap

@[expose] public section
namespace CaseStudies.AlloyRlp

/-! Reviewed specs, no machine-code correctness proofs. The wire models reuse the independent Appendix B
prefix and canonical-integer definitions, not the allocator or Rust Vec layout. -/

/-- Shallow partition into complete encoded items. A nested list's own header
and extent are checked, but its contents are opaque, as documented for
PayloadView. Offsets are relative to the original input, and include headers.
The byte-length recursion bound does not cap the number of accepted items. -/
def rawItemSpans : Nat → Nat → List UInt8 → Except DecodeError (List (Nat × Nat))
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error (.header .inputTooShort)
  | fuel + 1, offset, bytes@(_ :: _) => do
    let (h, headerBytes) ← (decodeHeader bytes).mapError DecodeError.header
    let size := headerBytes + h.payloadLength
    let rest ← rawItemSpans fuel (offset + size) (bytes.drop size)
    .ok ((offset, size) :: rest)

structure RawResult where
  kind : Nat := 0
  offset : Nat := 0
  length : Nat := 0
  spans : List (Nat × Nat) := []
  consumed : Nat := 0
  error : Nat := 0
  deriving DecidableEq, Repr

/-- String borrows exactly its payload. List returns immediate item slices,
not decoded values, not recursively validated descendants. The outside suffix
is ignored; malformed immediate items discard the entire view. -/
def decodeRaw (bytes : List UInt8) : Except DecodeError RawResult := do
  let (h, offset) ← (decodeHeader bytes).mapError DecodeError.header
  let payload := (bytes.drop offset).take h.payloadLength
  if h.list then
    let spans ← rawItemSpans payload.length offset payload
    .ok { kind := 1, length := spans.length, spans, consumed := offset + h.payloadLength }
  else
    .ok { offset, length := payload.length, consumed := offset + h.payloadLength }

def decodeRawResult (bytes : List UInt8) : RawResult :=
  match decodeRaw bytes with
  | .ok value => value
  | .error e => { error := e.code }

def rawSpanBytes (spans : List (Nat × Nat)) : List UInt8 :=
  (spans.map fun (offset, length) => wordLE offset ++ wordLE length).flatten

def rawRecord (data capacity : Nat) (r : RawResult) : List UInt8 :=
  wordLE r.kind ++ wordLE r.offset ++ wordLE r.length ++ wordLE data ++
    wordLE capacity ++ wordLE r.consumed ++ wordLE r.error

/-- Vec<u8> is an integer LIST, including when nested. It is not an RLP
string. In particular [[0]] is c2 c1 80, not c2 81 00. -/
def encodeVecU8 (values : List UInt8) : List UInt8 :=
  let payload := (values.map fun b => encodeUInt b.toNat).flatten
  encodeHeader ⟨true, payload.length⟩ ++ payload

def encodeVecU64 := encodeListU64
def lengthVecU64 := listLengthU64

def encodeVecVecU8 (values : List (List UInt8)) : List UInt8 :=
  let payload := (values.map encodeVecU8).flatten
  encodeHeader ⟨true, payload.length⟩ ++ payload

def lengthVecVecU8 (values : List (List UInt8)) : Nat := (encodeVecVecU8 values).length

def decodeVecU8Items : Nat → List UInt8 → Except DecodeError (List (List UInt8))
  | _, [] => .ok []
  | 0, _ :: _ => .error (.header .inputTooShort)
  | fuel + 1, bytes@(_ :: _) => do
    let (value, consumed) ← decodeVecU8 bytes
    let rest ← decodeVecU8Items fuel (bytes.drop consumed)
    .ok (value :: rest)

def decodeVecVecU8 (bytes : List UInt8) : Except DecodeError (List (List UInt8) × Nat) := do
  let (payload, consumed) ← decodeBytesList bytes
  let values ← decodeVecU8Items payload.length payload
  .ok (values, consumed)

structure NestedResult where
  values : List (List UInt8) := []
  consumed : Nat := 0
  error : Nat := 0
  deriving DecidableEq, Repr

def decodeVecVecU8Result (bytes : List UInt8) : NestedResult :=
  match decodeVecVecU8 bytes with
  | .ok (values, consumed) => ⟨values, consumed, 0⟩
  | .error e => { error := e.code }

def encodeVecU64Result (values : List Nat) : HeapResult :=
  heapByteResult (.ok (encodeVecU64 values, 0))

def encodeVecVecU8Result (values : List (List UInt8)) : HeapResult :=
  heapByteResult (.ok (encodeVecVecU8 values, 0))

/-- Append retains the maximal successfully decoded prefix on error, unlike
fresh Vec::decode. Consumed is zero on failure by wrapper policy; this hides
the local input cursor, NOT the partial mutation of the existing vector. -/
structure AppendResult where
  values : List Nat
  consumed : Nat := 0
  error : Nat := 0
  deriving DecidableEq, Repr

def appendUIntItems : Nat → List UInt8 → AppendResult
  | _, [] => ⟨[], 0, 0⟩
  | 0, _ :: _ => ⟨[], 0, 1⟩
  | fuel + 1, bytes@(_ :: _) =>
    match decodeU64 bytes with
    | .error e => ⟨[], 0, e.code⟩
    | .ok (value, consumed) =>
      let rest := appendUIntItems fuel (bytes.drop consumed)
      { rest with values := value :: rest.values }

def decodeAppendU64 (old : List Nat) (bytes : List UInt8) : AppendResult :=
  match decodeBytesList bytes with
  | .error e => ⟨old, 0, e.code⟩
  | .ok (payload, consumed) =>
    let r := appendUIntItems payload.length payload
    ⟨old ++ r.values, if r.error = 0 then consumed else 0, r.error⟩

/-- Append always reissues ownership, even on error, so heapRecord (which
zeros errors for fresh outputs) is deliberately NOT used here. -/
def appendRecord (data capacity : Nat) (r : AppendResult) : List UInt8 :=
  wordLE data ++ wordLE r.values.length ++ wordLE capacity ++
    wordLE r.consumed ++ wordLE r.error

end CaseStudies.AlloyRlp
