module

public import CaseStudies.AlloyRlp.Proofs.NonZeroFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- The actual Tier C export, with no validity or nonzero-input precondition. -/
theorem nonZero_placed [NonZeroPlaced] (bytes initial : List UInt8) :
    let prog := nzPC1.rebase nzPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_nonzero_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded nzMpl
        (nonZeroDecodeSpec nzMpl bytes initial)) := by
  cases bytes with
  | nil => exact nz_empty initial
  | cons first tail =>
    by_cases hf : ScalarFallback 8 (first :: tail)
    · exact nz_fallback_cons first tail initial hf
    · exact nz_fast first tail initial hf

theorem decodeNonZeroU64_ok : DecodeNonZeroU64Correct := by
  intro bytes initial
  refine ⟨by decide, 1, 0, by decide, fun mpl hpl => ?_⟩
  letI : NonZeroPlaced := ⟨mpl, hpl⟩
  have h := nonZero_placed bytes initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_decode_nonzero_u64" = nzPl1.base := by
    have hlook : lookupBlockSym "rlp_decode_nonzero_u64"
        alloyRlpTierCMultiLib.blocks = some (1, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nzPl1,
      MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (nzPC1.rebase nzPl1.base (fun _ => none)) nzPl1.base
    (alloyRlpTierCMultiLib.withCodeLoaded nzMpl (nonZeroDecodeSpec nzMpl bytes initial))
  simpa only [Program.fnAddr_rebase, nzPC1_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
