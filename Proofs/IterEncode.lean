module

public import CaseStudies.AlloyRlp.Proofs.IterEncodeFail
public import CaseStudies.AlloyRlp.Proofs.IterEncodeFit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib

theorem listEncode_placed [RlpTierCPlaced] (values : List (BitVec 64)) (initial : List UInt8) :
    let prog := tcPC2.rebase tcPl2.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_iter_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (iterCallSpec tcMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          (u64Slice values) initial
          (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8)) := by
  by_cases he : values = []
  · subst values
    exact listEncode_empty initial
  · by_cases hf : listLengthU64 (values.map BitVec.toNat) ≤ initial.length
    · exact listEncode_fit values initial he hf
    · exact listEncode_fail values initial he hf

theorem listEncode_ok : EncodeIterU64Correct := by
  intro values initial
  refine ⟨by decide, 2, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := listEncode_placed values initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_encode_iter_u64" = tcPl2.base := by
    have hlook : lookupBlockSym "rlp_encode_iter_u64" alloyRlpTierCMultiLib.blocks = some (2, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl2, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC2.rebase tcPl2.base (fun _ => none)) tcPl2.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (iterCallSpec tcMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        (u64Slice values) initial
        (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8))
  simpa only [Program.fnAddr_rebase, tcPC2_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs.Iter
