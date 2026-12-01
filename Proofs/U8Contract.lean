module

public import CaseStudies.AlloyRlp.Proofs.U8Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem decodeU8_ok : DecodeU8Correct := by
  intro bytes initial
  refine ⟨by decide, 18, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC18.rebase rlpPl18.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_u8")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (scalarDecodeSpec rlpMpl decodeU8 bytes initial)) := by
    cases bytes with
    | nil => exact u8_empty initial
    | cons first tail =>
      by_cases hf : U8Fallback (first :: tail)
      · exact u8_fallback_cons first tail initial hf
      · have hfast : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = []) := by
          simp only [U8Fallback, not_or] at hf
          exact ⟨by omega, hf.2⟩
        exact u8_fast first tail initial hfast
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_u8" = rlpPl18.base := by
    have hlook : lookupBlockSym "rlp_decode_u8" alloyRlpMultiLib.blocks = some (18, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl18, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC18.rebase rlpPl18.base (fun _ => none)) rlpPl18.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeU8 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC18_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
