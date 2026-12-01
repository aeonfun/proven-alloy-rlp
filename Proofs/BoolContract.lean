module

public import CaseStudies.AlloyRlp.Proofs.BoolFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem decodeBool_ok : DecodeBoolCorrect := by
  intro bytes initial
  refine ⟨by decide, 11, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC11.rebase rlpPl11.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_bool")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (boolDecodeSpec rlpMpl bytes initial)) := by
    cases bytes with
    | nil => exact bool_empty initial
    | cons first tail =>
      by_cases hf : U8Fallback (first :: tail)
      · exact bool_fallback_cons first tail initial hf
      · have hfast : first.toNat < 130 ∧ ¬(first.toNat = 129 ∧ tail = []) := by
          simp only [U8Fallback, not_or] at hf
          exact ⟨by omega, hf.2⟩
        exact bool_fast first tail initial hfast
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_bool" = rlpPl11.base := by
    have hlook : lookupBlockSym "rlp_decode_bool" alloyRlpMultiLib.blocks = some (11, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl11, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC11.rebase rlpPl11.base (fun _ => none)) rlpPl11.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (boolDecodeSpec rlpMpl bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC11_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
