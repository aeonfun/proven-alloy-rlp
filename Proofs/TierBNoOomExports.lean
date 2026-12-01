module

public import CaseStudies.AlloyRlp.Proofs.TierBMallocNoOom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapEncodeU64_noOom (ctx : HeapContext) (value : BitVec 64) (initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat)) := by
  refine ⟨by decide, 14, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapEncodeU64_noOom_placed ctx value initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_encode_u64_vec" = heapPl14.base := by
    have hl : lookupBlockSym "rlp_encode_u64_vec" alloyRlpHeapMultiLib.blocks = some (14, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl14, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC14.rebase heapPl14.base (fun _ => none)) heapPl14.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat)))
  simpa only [Program.fnAddr_rebase, heapPC14_fnOff_0x0, BitVec.add_zero] using ht

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapBytesEncode_noOom (ctx : HeapContext) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_bytes_vec"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes)) := by
  refine ⟨by decide, 13, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapBytesEncode_noOom_placed ctx bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_encode_bytes_vec" = heapPl13.base := by
    have hl : lookupBlockSym "rlp_encode_bytes_vec" alloyRlpHeapMultiLib.blocks = some (13, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl13, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC13.rebase heapPl13.base (fun _ => none)) heapPl13.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC13_fnOff_0x0, BitVec.add_zero] using ht

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapString_noOom (ctx : HeapContext) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes)) := by
  refine ⟨by decide, 10, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapString_noOom_placed ctx bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_string" = heapPl10.base := by
    have hl : lookupBlockSym "rlp_decode_string" alloyRlpHeapMultiLib.blocks = some (10, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl10, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC10.rebase heapPl10.base (fun _ => none)) heapPl10.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC10_fnOff_0x0, BitVec.add_zero] using ht

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapBytes_noOom (ctx : HeapContext) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)) := by
  refine ⟨by decide, 9, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapBytes_noOom_placed ctx bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_bytes" = heapPl9.base := by
    have hl : lookupBlockSym "rlp_decode_bytes" alloyRlpHeapMultiLib.blocks = some (9, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl9, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC9.rebase heapPl9.base (fun _ => none)) heapPl9.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC9_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
