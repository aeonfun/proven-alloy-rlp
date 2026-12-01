module

public import CaseStudies.AlloyRlp.Spec.ProcessState
public import CaseStudies.AlloyRlp.Spec.Encode
public import CaseStudies.AlloyRlp.Generated.AlloyRlpPlacedObj

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64

/-- Little-endian ABI storage, independent of RLP's big-endian wire format. -/
def wordLE (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (n / 256^i)

def fourWords (fields : Nat × Nat × Nat × Nat) : List UInt8 :=
  wordLE fields.1 ++ wordLE fields.2.1 ++ wordLE fields.2.2.1 ++ wordLE fields.2.2.2

def arrayRecord (fields : List UInt8 × Nat × Nat) : List UInt8 :=
  fields.1 ++ wordLE fields.2.1 ++ wordLE fields.2.2

structure CallMemory where
  input : BitVec 64
  output : BitVec 64
  sp : BitVec 64

/-- Explicit caller-provided scratch, not a heap or an unconstrained memory
frame. The draft contracts grant 4096 bytes below SP, disjoint from the input,
output, and library data. Their contents may change; SP and callee-saved
registers are preserved by subroutine_ok. Future proofs may tighten this bound. -/
def scratchBytes : Nat := 4096

/-- Common concrete ABI contract. ALL input is read-only, exact initialized
output bytes are owned and returned, including the unchanged unused suffix.
Only output and the explicit stack scratch may be written. No runtime hooks,
allocation assumptions, instruction overrides, or arbitrary writable frame are
installed. Library constants are supplied through dataInit and preserved.

This is a draft statement, not a theorem. `extra` gives type/record shape
domains only; it must not restrict which input byte sequences can be decoded. -/
def callSpec (mpl : Obj.MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64))
    (input initial : List UInt8) (result : Nat × List UInt8)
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
    alloyRlpMultiLib.dataInit mpl
  post := fun m s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 result.1 ∧ NonHeapProcPreserved s0 sf⌝ ∗
    inputBytes m.input input ∗
    pointsToBytes m.output (result.2.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    alloyRlpMultiLib.dataInit mpl

def decoderArgs (bytes : List UInt8) (m : CallMemory) : List (Reg × BitVec 64) :=
  [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length), (.x2, m.output)]

def recordSpec (mpl : Obj.MultiPlacement) (bytes initial record : List UInt8)
    (code : Nat) : Spec CallMemory :=
  callSpec mpl (decoderArgs bytes) bytes initial (code, record)
    (initial.length = record.length) 1 8

def headerDecodeTierASpec (mpl : Obj.MultiPlacement) (bytes initial : List UInt8) :=
  recordSpec mpl bytes initial (fourWords (outputFields bytes)) (outputFields bytes).2.2.2

def sliceDecodeSpec (mpl : Obj.MultiPlacement) (decode : List UInt8 → DecodeResult (List UInt8))
    (bytes initial : List UInt8) :=
  let fields := sliceFields (decode bytes)
  recordSpec mpl bytes initial (fourWords fields) fields.2.2.2

def scalarDecodeSpec (mpl : Obj.MultiPlacement) (decode : List UInt8 → DecodeResult Nat)
    (bytes initial : List UInt8) :=
  let fields := scalarFields (decode bytes)
  recordSpec mpl bytes initial (fourWords fields) fields.2.2.2

def boolDecodeSpec (mpl : Obj.MultiPlacement) (bytes initial : List UInt8) :=
  recordSpec mpl bytes initial (fourWords (boolFields bytes)) (boolFields bytes).2.2.2

def arrayDecodeSpec (mpl : Obj.MultiPlacement) (decode : List UInt8 → DecodeResult (List UInt8))
    (bytes initial : List UInt8) :=
  let fields := arrayFields (decode bytes)
  recordSpec mpl bytes initial (arrayRecord fields) fields.2.2

/-- All-input placement-generic targets. These definitions assert no proof. The
retained header theorem uses its original, byte-identical single-block view. -/
def HeaderDecodeTierACorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_header_decode"
    (fun mpl => headerDecodeTierASpec mpl bytes initial)

def HeaderDecodeBytesStringCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_header_decode_bytes_string"
    (fun mpl => sliceDecodeSpec mpl decodeBytesString bytes initial)

def HeaderDecodeBytesListCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_header_decode_bytes_list"
    (fun mpl => sliceDecodeSpec mpl decodeBytesList bytes initial)

def HeaderDecodeStrCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_header_decode_str"
    (fun mpl => sliceDecodeSpec mpl decodeStr bytes initial)

def DecodeBoolCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_bool"
    (fun mpl => boolDecodeSpec mpl bytes initial)

def DecodeU8Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u8"
    (fun mpl => scalarDecodeSpec mpl decodeU8 bytes initial)

def DecodeU16Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u16"
    (fun mpl => scalarDecodeSpec mpl decodeU16 bytes initial)

def DecodeU32Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u32"
    (fun mpl => scalarDecodeSpec mpl decodeU32 bytes initial)

def DecodeU64Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u64"
    (fun mpl => scalarDecodeSpec mpl decodeU64 bytes initial)

def DecodeU128Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u128"
    (fun mpl => scalarDecodeSpec mpl decodeU128 bytes initial)

def DecodeArray20Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_array20"
    (fun mpl => arrayDecodeSpec mpl decodeArray20 bytes initial)

def DecodeArray32Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_array32"
    (fun mpl => arrayDecodeSpec mpl decodeArray32 bytes initial)

def DecodeExactU64Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_exact_u64"
    (fun mpl => scalarDecodeSpec mpl decodeExactU64 bytes initial)

def DecodeExactArray32Correct : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_exact_array32"
    (fun mpl => arrayDecodeSpec mpl decodeExactArray32 bytes initial)

/-- No output or input memory is accessed by scalar length exports. -/
def lengthSpec (mpl : Obj.MultiPlacement) (args : List (Reg × BitVec 64))
    (size : Nat) : Spec CallMemory :=
  callSpec mpl (fun _ => args) [] [] (size, [])

def HeaderLengthCorrect : Prop :=
  ∀ (flag size : BitVec 64), alloyRlpMultiLib.subroutineOk "rlp_header_length"
    (fun mpl => lengthSpec mpl [(.x0, flag), (.x1, size)]
      (headerLength ⟨flag != 0, size.toNat⟩))

def HeaderEncodeCorrect : Prop :=
  ∀ (flag size : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_header_encode"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, flag), (.x1, size), (.x2, m.output),
        (.x3, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeHeader ⟨flag != 0, size.toNat⟩) initial))

def BoolLengthCorrect : Prop :=
  ∀ flag : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_bool"
    (fun mpl => lengthSpec mpl [(.x0, flag)] (boolLength (flag != 0)))

def BoolEncodeCorrect : Prop :=
  ∀ (flag : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_bool"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, flag), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeBool (flag != 0)) initial))

def U64LengthCorrect : Prop :=
  ∀ value : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_u64"
    (fun mpl => lengthSpec mpl [(.x0, value)] (u64Length value.toNat))

def U64EncodeCorrect : Prop :=
  ∀ (value : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_u64"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeU64 value.toNat) initial))

def u128Value (lo hi : BitVec 64) : Nat := lo.toNat + 2^64 * hi.toNat

def U128LengthCorrect : Prop :=
  ∀ lo hi : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_u128"
    (fun mpl => lengthSpec mpl [(.x0, lo), (.x1, hi)] (u128Length (u128Value lo hi)))

def U128EncodeCorrect : Prop :=
  ∀ (lo hi : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_u128"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
        (.x3, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial))

def BytesLengthCorrect : Prop :=
  ∀ bytes, alloyRlpMultiLib.subroutineOk "rlp_length_bytes"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
      bytes [] (bytesLength bytes, []))

def BytesEncodeCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_encode_bytes"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
      bytes initial (encodeInto (encodeBytes bytes) initial))

def Array32LengthCorrect : Prop :=
  ∀ bytes, alloyRlpMultiLib.subroutineOk "rlp_length_array32"
    (fun mpl => callSpec mpl (fun m => [(.x0, m.input)])
      bytes [] (array32Length bytes, []) (bytes.length = 32))

def Array32EncodeCorrect : Prop :=
  ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_encode_array32"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      bytes initial (encodeInto (encodeArray32 bytes) initial) (bytes.length = 32))

/-- ABI for &[u64]: eight little-endian bytes per value, NOT wire-format RLP. -/
def u64Slice (values : List (BitVec 64)) : List UInt8 :=
  (values.map fun v => wordLE v.toNat).flatten

def ListLengthU64Correct : Prop :=
  ∀ values : List (BitVec 64), alloyRlpMultiLib.subroutineOk "rlp_list_length_u64"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)])
      (u64Slice values) [] (listLengthU64 (values.map BitVec.toNat), []) True 8)

def EncodeListU64Correct : Prop :=
  ∀ (values : List (BitVec 64)) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_list_u64"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
      (u64Slice values) initial (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial)
      True 8)

end CaseStudies.AlloyRlp
