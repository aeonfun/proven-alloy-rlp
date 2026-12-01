module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowFrame
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPost
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly

/-! Historical targets, retained only to check their counterexamples.
These are not the public Tier B specifications. The arbitrary-interface targets
were never established, and the universal allocator premise is uninhabited. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs VerifiedLibraries.Mallocng.Proofs

def StaleHeapAllocatorTerminalOom (mpl : Obj.MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State) : Prop :=
  ∃ (sc : State) (request peak : Nat),
    Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧
        request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    request ≤ heapMaxRequest n + MaxAlignedAllocAlign ∧
    peak ≤ heapPeakCount h ∧
    MallocngOomCond Syscall.standard request peak sc sf

def staleHeapCallSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) : Spec CallMemory :=
  { heapCallSpec mpl h args bytes initial width result with
    onOom := fun _ s0 sf => ⌜StaleHeapAllocatorTerminalOom mpl h bytes.length s0 sf⌝ }

def StaleDecodeVecU8Correct : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))

def StaleDecodeBytesCorrect : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))

def StaleDecodeStringCorrect : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))

def StaleDecodeVecU64Correct : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))

def StaleEncodeU64VecCorrect : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ (value : BitVec 64) initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => staleHeapCallSpec mpl h
        (fun m => [(.x0, value), (.x1, m.output)])
        [] initial 1 (encodeU64VecResult value.toNat))

def StaleEncodeBytesVecCorrect : Prop :=
  ∀ (h : HeapContext), MallocngTopFacts h.iface → ∀ bytes initial,
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_bytes_vec"
      (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes))


def StaleDecodeVecU8CorrectWithAllocator : Prop :=
  ∀ (h : HeapContext), MallocngIfaceFacts h.iface →
    ∀ (mpl : MultiPlacement), AllocatorContract h.iface mpl →
      ∀ bytes initial,
        alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
          (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1
            (decodeVecU8Result bytes))

def StaleDecodeVecU8CorrectConcrete : Prop :=
  (∀ mpl : MultiPlacement,
      AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface mpl) →
    ∀ (h : HeapContext), h.iface = VerifiedLibraries.Mallocng.Proofs.mallocngIface →
      ∀ bytes initial,
        alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
          (fun mpl => staleHeapCallSpec mpl h (decoderArgs bytes) bytes initial 1
            (decodeVecU8Result bytes))

end CaseStudies.AlloyRlp.Testing
