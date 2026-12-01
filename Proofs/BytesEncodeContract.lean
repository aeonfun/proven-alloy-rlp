module

public import CaseStudies.AlloyRlp.Proofs.BytesEncodeShort
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeLong
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeSingle

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem bytesEncode_ok : BytesEncodeCorrect := by
  intro bytes initial
  refine ⟨by decide, 21, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC21.rebase rlpPl21.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_encode_bytes")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (callSpec rlpMpl
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
              (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
            bytes initial (encodeInto (encodeBytes bytes) initial))) := by
    by_cases hn : bytes.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
      exact bytesEncode_single b initial
    · by_cases hs : bytes.length < 56
      · exact bytesEncode_short bytes initial hn hs
      · exact bytesEncode_long bytes initial (by omega)
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_bytes" = rlpPl21.base := by
    have hlook : lookupBlockSym "rlp_encode_bytes" alloyRlpMultiLib.blocks = some (21, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl21, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC21.rebase rlpPl21.base (fun _ => none)) rlpPl21.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        bytes initial (encodeInto (encodeBytes bytes) initial)))
  simpa only [Program.fnAddr_rebase, rlpPC21_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
