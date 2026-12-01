module

public import CaseStudies.AlloyRlp.Proofs.Str

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem headerDecodeStr_ok : HeaderDecodeStrCorrect := by
  intro bytes initial
  refine ⟨by decide, 28, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (sliceDecodeSpec rlpMpl decodeStr bytes initial)) := by
    cases bytes with
    | nil => exact str_empty initial
    | cons first tail => exact str_cons first tail initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_header_decode_str" =
      rlpPl28.base := by
    have hlook : lookupBlockSym "rlp_header_decode_str"
        alloyRlpMultiLib.blocks = some (28, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl28, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC28.rebase rlpPl28.base (fun _ => none)) rlpPl28.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (sliceDecodeSpec rlpMpl decodeStr bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC28_fnOff_0x0,
    BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
