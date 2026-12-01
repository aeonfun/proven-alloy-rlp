module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 31 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
def array32LengthCharSyms := sym_chars_of% rlpProg31
theorem array32LengthSyms_eq : rlpLib31.text.symbols = toStringSymbols array32LengthCharSyms := rfl
theorem array32LengthSyms_fresh : allFreshCharSymbols array32LengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC31 rlpLib31 array32LengthCharSyms array32LengthSyms_eq array32LengthSyms_fresh

arm64_proof_prelude

theorem array32Length_placed [RlpPlaced] (bytes : List UInt8) :
    let prog := rlpPC31.rebase rlpPl31.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl (fun m => [(.x0, m.input)])
          bytes [] (array32Length bytes, []) (bytes.length = 32))) := by
  dsimp only
  wp_entry
  have hlen : bytes.length = 32 := by assumption
  have hm : array32Length bytes = 33 := by
    simp [array32Length, encodeArray32, encodeBytes_short bytes (by omega) (by omega), hlen]
  simp only [hm, scratchBytes, inputBytes, List.map_nil, pointsToBytes_nil]
  wp_steps
  wp_done

theorem array32Length_ok : Array32LengthCorrect := by
  intro bytes
  refine ⟨by decide, 31, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := array32Length_placed bytes
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_length_array32" = rlpPl31.base := by
    have hlook : lookupBlockSym "rlp_length_array32" alloyRlpMultiLib.blocks = some (31, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl31, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC31.rebase rlpPl31.base (fun _ => none)) rlpPl31.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl (fun m => [(.x0, m.input)])
        bytes [] (array32Length bytes, []) (bytes.length = 32)))
  simpa only [Program.fnAddr_rebase, rlpPC31_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
