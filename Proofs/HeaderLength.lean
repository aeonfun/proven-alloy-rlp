module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 30 alloyRlpMultiLib RlpPlaced 6 rebase rho sub [0 → 20]
def headerLengthCharSyms := sym_chars_of% rlpProg30
theorem headerLengthSyms_eq : rlpLib30.text.symbols = toStringSymbols headerLengthCharSyms := rfl
theorem headerLengthSyms_fresh : allFreshCharSymbols headerLengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC30 rlpLib30 headerLengthCharSyms headerLengthSyms_eq headerLengthSyms_fresh

arm64_proof_prelude

theorem headerLength_placed [RlpPlaced] (flag size : BitVec 64) :
    let prog := rlpPC30.rebase rlpPl30.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_length")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (lengthSpec rlpMpl [(.x0, flag), (.x1, size)]
          (headerLength ⟨flag != 0, size.toNat⟩))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, flag), (.x1, size)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, flag) (by simp)
  have hx1 := hargs (.x1, size) (by simp)
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil,
    pointsToBytes_nil, emp_sepConj]
  by_cases hs : size.toNat < 56
  · rw [headerLength_short _ _ hs]
    wp_steps
    wp_done
  · rw [← headerLength_clz _ size (by omega)]
    wp_steps
    wp_done

theorem headerLength_ok : HeaderLengthCorrect := by
  intro flag size
  refine ⟨by decide, 30, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := headerLength_placed flag size
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_header_length" = rlpPl30.base := by
    have hlook : lookupBlockSym "rlp_header_length" alloyRlpMultiLib.blocks = some (30, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl30, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC30.rebase rlpPl30.base (fun _ => none)) rlpPl30.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (lengthSpec rlpMpl [(.x0, flag), (.x1, size)] (headerLength ⟨flag != 0, size.toNat⟩)))
  simpa only [Program.fnAddr_rebase, rlpPC30_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
