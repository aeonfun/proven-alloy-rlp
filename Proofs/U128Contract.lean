module

public import CaseStudies.AlloyRlp.Proofs.U128Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem decodeU128_ok : DecodeU128Correct := by
  intro bytes initial
  refine ⟨by decide, 14, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC14.rebase rlpPl14.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_u128")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (scalarDecodeSpec rlpMpl decodeU128 bytes initial)) := by
    cases bytes with
    | nil => exact u128_empty initial
    | cons first tail =>
      by_cases hf : ScalarFallback 16 (first :: tail)
      · exact u128_fallback_cons first tail initial hf
      · exact u128_fast first tail initial hf
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_u128" = rlpPl14.base := by
    have hlook : lookupBlockSym "rlp_decode_u128" alloyRlpMultiLib.blocks = some (14, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl14, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC14.rebase rlpPl14.base (fun _ => none)) rlpPl14.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeU128 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC14_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
