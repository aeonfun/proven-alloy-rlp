module

public import CaseStudies.AlloyRlp.Proofs.ListEncodeFail
public import CaseStudies.AlloyRlp.Proofs.ListEncodeFit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem listEncode_placed [RlpPlaced] (values : List (BitVec 64)) (initial : List UInt8) :
    let prog := rlpPC22.rebase rlpPl22.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_list_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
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

theorem listEncode_ok : EncodeListU64Correct := by
  intro values initial
  refine ⟨by decide, 22, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := listEncode_placed values initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_list_u64" = rlpPl22.base := by
    have hlook : lookupBlockSym "rlp_encode_list_u64" alloyRlpMultiLib.blocks = some (22, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl22, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC22.rebase rlpPl22.base (fun _ => none)) rlpPl22.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        (u64Slice values) initial
        (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8))
  simpa only [Program.fnAddr_rebase, rlpPC22_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
