module

public import CaseStudies.AlloyRlp.Proofs.U32Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem decodeU32_ok : DecodeU32Correct := by
  intro bytes initial
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC16.rebase rlpPl16.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_u32")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (scalarDecodeSpec rlpMpl decodeU32 bytes initial)) := by
    cases bytes with
    | nil => exact u32_empty initial
    | cons first tail =>
      by_cases hf : ScalarFallback 4 (first :: tail)
      · exact u32_fallback_cons first tail initial hf
      · exact u32_fast first tail initial hf
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_u32" = rlpPl16.base := by
    have hlook : lookupBlockSym "rlp_decode_u32" alloyRlpMultiLib.blocks = some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl16, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC16.rebase rlpPl16.base (fun _ => none)) rlpPl16.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeU32 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC16_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
