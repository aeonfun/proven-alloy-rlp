module

public import CaseStudies.AlloyRlp.Proofs.TierBVectorNoOom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapVecU8_noOom (ctx : HeapContext) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)) := by
  refine ⟨by decide, 12, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapVecU8_noOom_placed ctx bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8" = heapPl12.base := by
    have hl : lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (12, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl12, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC12.rebase heapPl12.base (fun _ => none)) heapPl12.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)))
  simpa only [Program.fnAddr_rebase, heapPC12_fnOff_0x0, BitVec.add_zero] using ht

/-- Placement-generic no-OOM export with the unchanged Tier B resources. -/
theorem heapVecU64_noOom (ctx : HeapContext) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => heapNoOomCallSpec mpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)) := by
  refine ⟨by decide, 11, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapVecU64_noOom_placed ctx bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u64" = heapPl11.base := by
    have hl : lookupBlockSym "rlp_decode_vec_u64" alloyRlpHeapMultiLib.blocks = some (11, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl11, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC11.rebase heapPl11.base (fun _ => none)) heapPl11.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapNoOomCallSpec heapMpl {ctx with iface := J}
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)))
  simpa only [Program.fnAddr_rebase, heapPC11_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
