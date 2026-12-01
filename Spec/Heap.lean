module

public import CaseStudies.AlloyRlp.Spec.Contracts

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Partition a list payload into complete canonical unsigned integer items.
Every item occupies at least one byte, so the payload's byte length is a
mathematical recursion bound, not a limit on accepted vector length.
Items can never borrow bytes from beyond the enclosing list's boundary. -/
def decodeUIntItems (width : Nat) : Nat → List UInt8 → Except DecodeError (List Nat)
  | _, [] => .ok []
  | 0, _ :: _ => .error (.header .inputTooShort)
  | fuel + 1, bytes@(_ :: _) => do
    let (value, consumed) ← decodeUInt width bytes
    let rest ← decodeUIntItems width fuel (bytes.drop consumed)
    .ok (value :: rest)

/-- Appendix B list rule with typed integer elements. The outer list must be
complete; its payload must partition exactly into valid elements. An arbitrary
suffix AFTER the list is permitted, as for all non-exact Decodable exports. -/
def decodeUIntList (width : Nat) (bytes : List UInt8) :
    Except DecodeError (List Nat × Nat) := do
  let (payload, consumed) ← decodeBytesList bytes
  let values ← decodeUIntItems width payload.length payload
  .ok (values, consumed)

/-- Vec<u8> is a LIST of canonical u8 integers, not an RLP byte string.
In particular, an element zero is 0x80, not the literal byte 0x00. -/
def decodeVecU8 (bytes : List UInt8) : DecodeResult (List UInt8) :=
  (decodeUIntList 1 bytes).map fun (values, consumed) =>
    (values.map UInt8.ofNat, consumed)

def decodeVecU64 := decodeUIntList 8

/-- Ownership does not change the wire definition: Bytes contains arbitrary
binary string bytes, while String additionally requires Utf8Valid. -/
def decodeOwnedBytes := decodeBytesString
def decodeString := decodeStr

/-- The allocating encode helpers have exactly the same Appendix B wire
values as their caller-buffer counterparts, with no short-output sentinel. -/
def encodeU64Vec := encodeU64
def encodeBytesVec := encodeBytes

/-- Pure observable result, excluding allocator-chosen addresses/capacity.
Payload is exact initialized ABI memory (u64 elements are little-endian).
Length counts ELEMENTS, not bytes. Encoders have consumed = 0.
Failures discard partial values and zero every field except error. -/
structure HeapResult where
  payload : List UInt8 := []
  length : Nat := 0
  consumed : Nat := 0
  error : Nat := 0
  deriving DecidableEq, Repr

def heapByteResult (result : DecodeResult (List UInt8)) : HeapResult :=
  match result with
  | .ok (value, consumed) => ⟨value, value.length, consumed, 0⟩
  | .error e => { error := e.code }

def heapWordResult (result : DecodeResult (List Nat)) : HeapResult :=
  match result with
  | .ok (value, consumed) => ⟨(value.map wordLE).flatten, value.length, consumed, 0⟩
  | .error e => { error := e.code }

def decodeVecU8Result (bytes : List UInt8) := heapByteResult (decodeVecU8 bytes)
def decodeBytesResult (bytes : List UInt8) := heapByteResult (decodeOwnedBytes bytes)
def decodeStringResult (bytes : List UInt8) := heapByteResult (decodeString bytes)
def decodeVecU64Result (bytes : List UInt8) := heapWordResult (decodeVecU64 bytes)
def encodeU64VecResult (value : Nat) := heapByteResult (.ok (encodeU64Vec value, 0))
def encodeBytesVecResult (bytes : List UInt8) := heapByteResult (.ok (encodeBytesVec bytes, 0))

/-- Five initialized little-endian u64 words in repr(C) HeapOut order.
An error exposes neither a pointer nor capacity, even after partial allocation. -/
def heapRecord (data capacity : Nat) (result : HeapResult) : List UInt8 :=
  if result.error = 0 then
    wordLE data ++ wordLE result.length ++ wordLE capacity ++
      wordLE result.consumed ++ wordLE 0
  else
    wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE 0 ++ wordLE result.error

end CaseStudies.AlloyRlp
