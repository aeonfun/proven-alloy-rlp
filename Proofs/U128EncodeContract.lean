module

public import CaseStudies.AlloyRlp.Proofs.U128EncodeShort
public import CaseStudies.AlloyRlp.Proofs.U128EncodeLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem u128Encode_ok : U128EncodeCorrect := by
  intro lo hi initial
  refine ⟨by decide, 23, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC23.rebase rlpPl23.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_encode_u128")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (callSpec rlpMpl
            (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
              (.x3, BitVec.ofNat 64 initial.length)])
            [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial))) := by
    by_cases hs : u128Value lo hi < 128
    · exact u128Encode_short lo hi initial hs
    · exact u128Encode_long lo hi initial (by omega)
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_u128" = rlpPl23.base := by
    have hlook : lookupBlockSym "rlp_encode_u128" alloyRlpMultiLib.blocks = some (23, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl23, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC23.rebase rlpPl23.base (fun _ => none)) rlpPl23.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
          (.x3, BitVec.ofNat 64 initial.length)])
        [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial)))
  simpa only [Program.fnAddr_rebase, rlpPC23_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
