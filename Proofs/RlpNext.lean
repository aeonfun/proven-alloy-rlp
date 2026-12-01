module

public import CaseStudies.AlloyRlp.Proofs.RlpNextFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNext
open Arm64 Arm64.Obj ProofLib

theorem next_placed [RlpTierCPlaced] (payload initial : List UInt8) :
    let prog := ntPC5.rebase ntPl5.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_get_next_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl (rlpNextSpec tcMpl payload initial)) := by
  cases payload with
  | nil => exact next_empty initial
  | cons first tail =>
    by_cases hf : ScalarFallback 8 (first :: tail)
    · exact next_fallback first tail initial hf
    · exact next_fast first tail initial hf

theorem rlpGetNext_ok : RlpGetNextU64Correct := by
  intro payload initial
  refine ⟨by decide, 5, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := next_placed payload initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_get_next_u64" = ntPl5.base := by
    have hlook : lookupBlockSym "rlp_get_next_u64" alloyRlpTierCMultiLib.blocks = some (5, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, ntPl5, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (ntPC5.rebase ntPl5.base (fun _ => none)) ntPl5.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl (rlpNextSpec tcMpl payload initial))
  simpa only [Program.fnAddr_rebase, ntPC5_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs.TCNext
