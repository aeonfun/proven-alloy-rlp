module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.U128EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 34 alloyRlpMultiLib RlpPlaced 11 rebase rho sub [0 → 40]
def u128LengthCharSyms := sym_chars_of% rlpProg34
theorem u128LengthSyms_eq : rlpLib34.text.symbols = toStringSymbols u128LengthCharSyms := rfl
theorem u128LengthSyms_fresh : allFreshCharSymbols u128LengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC34 rlpLib34 u128LengthCharSyms u128LengthSyms_eq u128LengthSyms_fresh

arm64_proof_prelude

theorem u128Length_placed [RlpPlaced] (lo hi : BitVec 64) :
    let prog := rlpPC34.rebase rlpPl34.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_u128")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (lengthSpec rlpMpl [(.x0, lo), (.x1, hi)] (u128Length (u128Value lo hi)))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, lo), (.x1, hi)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, lo) (by simp)
  have hx1 := hargs (.x1, hi) (by simp)
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil,
    pointsToBytes_nil, emp_sepConj]
  by_cases hs : u128Value lo hi < 128
  · rw [show u128Length (u128Value lo hi) = 1 from u64Length_short _ hs]
    wp_steps
    wp_done
  · have hn : u128Value lo hi ≠ 0 := by omega
    have hl : (u128Value lo hi).log2 < 128 := (Nat.log2_lt hn).2 (u128Value_bound lo hi)
    have hshift := u128_clz_bytes_selected lo hi hn
    rw [u128Length_long lo hi (by omega)]
    wp_steps
    wp_done

theorem u128Length_ok : U128LengthCorrect := by
  intro lo hi
  refine ⟨by decide, 34, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := u128Length_placed lo hi
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_length_u128" = rlpPl34.base := by
    have hlook : lookupBlockSym "rlp_length_u128" alloyRlpMultiLib.blocks = some (34, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl34, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC34.rebase rlpPl34.base (fun _ => none)) rlpPl34.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (lengthSpec rlpMpl [(.x0, lo), (.x1, hi)] (u128Length (u128Value lo hi))))
  simpa only [Program.fnAddr_rebase, rlpPC34_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
