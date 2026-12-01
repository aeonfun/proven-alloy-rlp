module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawEmptyList
public import CaseStudies.AlloyRlp.Proofs.HeaderRawLongOne

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib

/-! Assembly of completed paths. These intermediate results are deliberately
not exported from Theorems.lean as an all-input decoder theorem. -/

theorem raw_shortPrefix_placed [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8) (hp : first.toNat < 184) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail)))) := by
  by_cases hlit : first.toNat < 128
  · exact raw_literal_placed h first tail initial hlit
  · by_cases h81 : first.toNat = 129
    · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
      subst first
      cases tail with
      | nil => exact raw_81_empty_placed h initial
      | cons second rest => exact raw_81_placed h second rest initial
    · exact raw_shortString_placed h first tail initial ⟨by omega, by omega⟩ h81

theorem raw_shortPrefix (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8) (hp : first.toNat < 184) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawSpec mpl h (first :: tail) initial (decodeRawResult (first :: tail))) := by
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpRawPlaced := ⟨mpl, hpl⟩
  have ht := raw_shortPrefix_placed h first tail initial hp
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
    have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks =
        some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
    (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
      (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail))))
  simpa only [Program.fnAddr_rebase, rawPC16_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs.Raw
