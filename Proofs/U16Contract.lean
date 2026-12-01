module

public import CaseStudies.AlloyRlp.Proofs.U16Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem decodeU16_ok : DecodeU16Correct := by
  intro bytes initial
  refine ⟨by decide, 15, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC15.rebase rlpPl15.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_u16")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (scalarDecodeSpec rlpMpl decodeU16 bytes initial)) := by
    cases bytes with
    | nil => exact u16_empty initial
    | cons first tail =>
      by_cases hf : ScalarFallback 2 (first :: tail)
      · exact u16_fallback_cons first tail initial hf
      · exact u16_fast first tail initial hf
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_u16" = rlpPl15.base := by
    have hlook : lookupBlockSym "rlp_decode_u16" alloyRlpMultiLib.blocks = some (15, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl15, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC15.rebase rlpPl15.base (fun _ => none)) rlpPl15.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeU16 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC15_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
