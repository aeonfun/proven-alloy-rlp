module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import CaseStudies.AlloyRlp.Spec.HeapNoOomContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface

/-! Public Tier B targets at the concrete stock mallocng interface.
The allocator premise is guarded by the same Placeable predicate as subroutineOk.
The unconditional targets discharge that premise using the proved allocator.
All six exports exclude terminal OOM under unchanged resources, including
the two growing vector decoders. All target bodies use specification vocabulary only. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj

def DecodeVecU8Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))

def DecodeVecU8CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))

def DecodeBytesCorrect : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))

def DecodeBytesCorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))

def DecodeStringCorrect : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))

def DecodeStringCorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))

def DecodeVecU64Correct : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))

def DecodeVecU64CorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))

def EncodeU64VecCorrect : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl)
    (value : BitVec 64) (initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat))

def EncodeU64VecCorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (value : BitVec 64) (initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat))

def EncodeBytesVecCorrect : Prop :=
  ∀ (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_bytes_vec"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes))

def EncodeBytesVecCorrectUnconditional : Prop :=
  ∀ (ctx : HeapContext)
    (bytes initial : List UInt8),
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_bytes_vec"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes))

end CaseStudies.AlloyRlp
