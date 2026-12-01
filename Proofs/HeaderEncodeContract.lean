module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodeLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem headerEncode_ok : HeaderEncodeCorrect := by
  intro flag size initial
  refine ⟨by decide, 29, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC29.rebase rlpPl29.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_header_encode")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (callSpec rlpMpl
            (fun m => [(.x0, flag), (.x1, size), (.x2, m.output),
              (.x3, BitVec.ofNat 64 initial.length)])
            [] initial (encodeInto (encodeHeader ⟨flag != 0, size.toNat⟩) initial))) := by
    by_cases hs : size.toNat < 56
    · exact headerEncode_short flag size initial hs
    · exact headerEncode_long flag size initial (by omega)
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_header_encode" = rlpPl29.base := by
    have hlook : lookupBlockSym "rlp_header_encode" alloyRlpMultiLib.blocks = some (29, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl29, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC29.rebase rlpPl29.base (fun _ => none)) rlpPl29.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, flag), (.x1, size), (.x2, m.output),
          (.x3, BitVec.ofNat 64 initial.length)])
        [] initial (encodeInto (encodeHeader ⟨flag != 0, size.toNat⟩) initial)))
  simpa only [Program.fnAddr_rebase, rlpPC29_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
