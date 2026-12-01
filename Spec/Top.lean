module

public import CaseStudies.AlloyRlp.Spec.ProcessState
public import Arm64
public import CaseStudies.AlloyRlp.Generated.AlloyRlpHeaderPlacedObj

@[expose] public section
namespace CaseStudies.AlloyRlp

deriving instance DecidableEq for Except

inductive RlpError where
  | inputTooShort
  | nonCanonicalSingleByte
  | leadingZero
  | nonCanonicalSize
  | inputTooBig
  deriving DecidableEq, Repr

structure Header where
  list : Bool
  payloadLength : Nat
  deriving DecidableEq, Repr

/-- Positional, unsigned, big-endian interpretation. No machine arithmetic. -/
def bigEndian (digits : List UInt8) : Nat :=
  digits.foldl (fun n b => 256 * n + b.toNat) 0

/-- An explicit header specifies a payload already present after its header. -/
def explicitHeader (bytes : List UInt8) (list : Bool) (size headerBytes : Nat) :
    Except RlpError (Header × Nat) :=
  if headerBytes + size ≤ bytes.length then
    .ok (⟨list, size⟩, headerBytes)
  else .error .inputTooShort

/--
RLP header decoding, following the five prefix classes of Yellow Paper Appendix B.
This recognizes an outer header, not the recursive contents of list payloads.
The `Nat` in a successful result counts header bytes only: a literal byte has no
separate header, so its count is zero. Bytes after the first item are permitted.

An absent length field is a truncation; an existing field with a leading zero
is noncanonical; a long form for a length below 56 is noncanonical. These
structural errors take precedence over an absent payload. AArch64 usize is 64 bits.
-/
def decodeHeader (bytes : List UInt8) : Except RlpError (Header × Nat) :=
  match bytes with
  | [] => .error .inputTooShort
  | first :: tail =>
    let p := first.toNat
    if p < 128 then .ok (⟨false, 1⟩, 0)
    else if p ≤ 183 then
      let size := p - 128
      if size = 1 ∧ (tail.head?.map UInt8.toNat).getD 128 < 128 then
        .error .nonCanonicalSingleByte
      else explicitHeader bytes false size 1
    else if 192 ≤ p ∧ p ≤ 247 then
      explicitHeader bytes true (p - 192) 1
    else
      let isList := 248 ≤ p
      let width := p - (if isList then 247 else 183)
      let digits := tail.take width
      if digits.length < width then .error .inputTooShort
      else if digits.head? = some 0 then .error .leadingZero
      else
        let size := bigEndian digits
        if 2 ^ 64 ≤ size then .error .inputTooBig
        else if size ≤ 55 then .error .nonCanonicalSize
        else explicitHeader bytes isList size (1 + width)

def RlpError.code : RlpError → Nat
  | .inputTooShort => 1
  | .nonCanonicalSingleByte => 2
  | .leadingZero => 3
  | .nonCanonicalSize => 4
  | .inputTooBig => 5

/-- The exact four u64 fields of the wrapper, in increasing address order. -/
def outputFields (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  match decodeHeader bytes with
  | .ok (h, consumed) => (if h.list then 1 else 0, h.payloadLength, consumed, 0)
  | .error e => (0, 0, 0, e.code)

open Arm64

def inputBytes (buf : BitVec 64) (bytes : List UInt8) : SepProp :=
  pointsToBytesRO buf (bytes.map UInt8.toBitVec)

def outputWords (out : BitVec 64) (a b c d : BitVec 64) : SepProp :=
  (out ↦₆₄ a) ∗ ((out + 8#64) ↦₆₄ b) ∗
  ((out + 16#64) ↦₆₄ c) ∗ ((out + 24#64) ↦₆₄ d)

def expectedOutput (out : BitVec 64) (bytes : List UInt8) : SepProp :=
  let (a, b, c, d) := outputFields bytes
  outputWords out (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
    (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)

/-- All input bytes are borrowed read-only. Only the disjoint output is owned
for writing; no stack space or other writable memory is granted. -/
def headerDecodeSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64) where
  pre := fun (buf, out) s =>
    ⌜s.readReg64 .x0 = buf ∧
      s.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧
      s.readReg64 .x2 = out ∧
      bytes.length < 2 ^ 64 ∧
      buf.toNat + bytes.length ≤ 2 ^ 64 ∧
      out.toNat + 32 ≤ 2 ^ 64⌝ ∗
    inputBytes buf bytes ∗ memRegion out 32
  post := fun (buf, out) s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (outputFields bytes).2.2.2 ∧ NonHeapProcPreserved s0 sf⌝ ∗
    inputBytes buf bytes ∗ expectedOutput out bytes

/-- Requested all-buffer placement-generic total-correctness statement. -/
def HeaderDecodeCorrect : Prop :=
  ∀ bytes : List UInt8,
    alloyRlpHeaderLib.subroutineOk "rlp_header_decode" (fun _ => headerDecodeSpec bytes)

/-- First milestone, not the all-buffer statement. -/
def HeaderDecodeEmptyCorrect : Prop :=
  alloyRlpHeaderLib.subroutineOk "rlp_header_decode" (fun _ => headerDecodeSpec [])

end CaseStudies.AlloyRlp
