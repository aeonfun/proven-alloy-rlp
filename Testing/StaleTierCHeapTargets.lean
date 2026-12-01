module

import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

/-! Historical draft targets. No public theorem had these types. In particular,
the MallocngTopFacts premise is not the placement-guarded allocator premise
used by the machine proofs. They are retained only for review history. -/

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj VerifiedLibraries.Mallocng

def StaleHeaderDecodeRawCorrect : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ (bytes initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => tierCHeapCallSpec mpl h bytes.length 56 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCRawOutput h bytes.length m.output (decodeRawResult bytes) budget)
        (decodeRawResult bytes).error
        (fun h _ => TierCRawCallResourcesFit h bytes))

def StaleTierCDecodeVecU64Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => tierCFreshSpec mpl h bytes initial (decodeVecU64Result bytes))

def StaleDecodeVecVecU8Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ (bytes initial : List UInt8),
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
      (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput h bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes))

def StaleEncodeVecU64Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ values initial,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl h values initial false)
def StaleLengthVecU64Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ values,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl h values [] true)

def StaleEncodeVecVecU8Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ values ptrs initial,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl h values ptrs initial false)
def StaleLengthVecVecU8Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface → ∀ values ptrs,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl h values ptrs [] true)

def StaleDecodeAppendU64Correct : Prop :=
  ∀ h : HeapContext, MallocngTopFacts h.iface →
    ∀ bytes old data capacity oldConsumed oldError,
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
      (fun mpl => tierCAppendSpec mpl h bytes old data capacity oldConsumed oldError)

end CaseStudies.AlloyRlp.Testing
