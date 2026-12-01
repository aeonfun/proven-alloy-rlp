module

public import CaseStudies.AlloyRlp.Proofs.Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 32 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
def boolLengthCharSyms := sym_chars_of% rlpProg32
theorem boolLengthSyms_eq : rlpLib32.text.symbols = toStringSymbols boolLengthCharSyms := rfl
theorem boolLengthSyms_fresh : allFreshCharSymbols boolLengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC32 rlpLib32 boolLengthCharSyms boolLengthSyms_eq boolLengthSyms_fresh

arm64_proof_prelude

theorem boolLength_placed [RlpPlaced] (flag : BitVec 64) :
    let prog := rlpPC32.rebase rlpPl32.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_bool")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (lengthSpec rlpMpl [(.x0, flag)] (boolLength (flag != 0)))) := by
  dsimp only
  wp_entry
  have hmodel : boolLength (flag != 0) = 1 := by
    by_cases hf : flag = 0#64 <;> simp [boolLength, encodeBool, hf]
  simp only [hmodel, scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil,
    pointsToBytes_nil, emp_sepConj]
  wp_steps
  wp_done

theorem boolLength_ok : BoolLengthCorrect := by
  intro flag
  refine ⟨by decide, 32, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := boolLength_placed flag
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_length_bool" = rlpPl32.base := by
    have hlook : lookupBlockSym "rlp_length_bool" alloyRlpMultiLib.blocks = some (32, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl32, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC32.rebase rlpPl32.base (fun _ => none)) rlpPl32.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (lengthSpec rlpMpl [(.x0, flag)] (boolLength (flag != 0))))
  simpa only [Program.fnAddr_rebase, rlpPC32_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
