module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj

/-! Exact public targets at the stock mallocng interface. Guarded targets use
the same placement restriction as the public theorems; unconditional targets
discharge the allocator premise. These replace unproved arbitrary-interface
draft targets, retained in Testing/StaleTierCHeapTargets.lean. -/

def HeaderDecodeRawCorrect : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => tierCHeapCallSpec mpl {ctx with iface := mallocngIface} bytes.length 56
        (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCRawOutput {ctx with iface := mallocngIface} bytes.length m.output (decodeRawResult bytes) budget)
        (decodeRawResult bytes).error
        (fun h _ => TierCRawCallResourcesFit h bytes))

def HeaderDecodeRawCorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => tierCHeapCallSpec mpl {ctx with iface := mallocngIface} bytes.length 56
        (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCRawOutput {ctx with iface := mallocngIface} bytes.length m.output (decodeRawResult bytes) budget)
        (decodeRawResult bytes).error
        (fun h _ => TierCRawCallResourcesFit h bytes))

def TierCDecodeVecU64Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => tierCFreshSpec mpl { ctx with iface := mallocngIface } bytes initial (decodeVecU64Result bytes))

def TierCDecodeVecU64CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes : List UInt8) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => tierCFreshSpec mpl { ctx with iface := mallocngIface } bytes initial (decodeVecU64Result bytes))

def DecodeVecVecU8Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
      (fun mpl => tierCHeapCallSpec mpl { ctx with iface := mallocngIface } bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
        (fun m => inputBytes m.input bytes ∗ Arm64.pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput { ctx with iface := mallocngIface } bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes))

def DecodeVecVecU8CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes : List UInt8) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
      (fun mpl => tierCHeapCallSpec mpl { ctx with iface := mallocngIface } bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
        (fun m => inputBytes m.input bytes ∗ Arm64.pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput { ctx with iface := mallocngIface } bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes))

def EncodeVecU64Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (values : List (BitVec 64)) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl { ctx with iface := mallocngIface } values initial false)

def EncodeVecU64CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (values : List (BitVec 64)) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl { ctx with iface := mallocngIface } values initial false)

def LengthVecU64Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (values : List (BitVec 64)),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl { ctx with iface := mallocngIface } values [] true)

def LengthVecU64CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (values : List (BitVec 64)),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl { ctx with iface := mallocngIface } values [] true)

def EncodeVecVecU8Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (values : List (List UInt8)) (ptrs : List (BitVec 64)) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { ctx with iface := mallocngIface } values ptrs initial false)

def EncodeVecVecU8CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (values : List (List UInt8)) (ptrs : List (BitVec 64)) (initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { ctx with iface := mallocngIface } values ptrs initial false)

def LengthVecVecU8Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (values : List (List UInt8)) (ptrs : List (BitVec 64)),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { ctx with iface := mallocngIface } values ptrs [] true)

def LengthVecVecU8CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (values : List (List UInt8)) (ptrs : List (BitVec 64)),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { ctx with iface := mallocngIface } values ptrs [] true)

def DecodeAppendU64Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
      (fun mpl => tierCAppendSpec mpl {ctx with iface := mallocngIface}
        bytes old data capacity oldConsumed oldError)

def DecodeAppendU64CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
      (fun mpl => tierCAppendSpec mpl {ctx with iface := mallocngIface}
        bytes old data capacity oldConsumed oldError)

end CaseStudies.AlloyRlp
