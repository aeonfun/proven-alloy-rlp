module

public import CaseStudies.AlloyRlp.Proofs.U64EncodeShort
public import CaseStudies.AlloyRlp.Proofs.U64EncodeLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem u64Encode_ok : U64EncodeCorrect := by
  intro value initial
  refine ⟨by decide, 24, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC24.rebase rlpPl24.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_encode_u64")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (callSpec rlpMpl
            (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
            [] initial (encodeInto (encodeU64 value.toNat) initial))) := by
    by_cases hs : value.toNat < 128
    · exact u64Encode_short value initial hs
    · exact u64Encode_long value initial (by omega)
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_u64" = rlpPl24.base := by
    have hlook : lookupBlockSym "rlp_encode_u64" alloyRlpMultiLib.blocks = some (24, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl24, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC24.rebase rlpPl24.base (fun _ => none)) rlpPl24.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (encodeInto (encodeU64 value.toNat) initial)))
  simpa only [Program.fnAddr_rebase, rlpPC24_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
