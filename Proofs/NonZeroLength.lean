module

public import CaseStudies.AlloyRlp.Proofs.TierCPlaced
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 6 alloyRlpTierCMultiLib RlpTierCPlaced 9 rebase rho sub [0 → 32]
def nonZeroLengthCharSyms := sym_chars_of% tcProg6
theorem nonZeroLengthSyms_eq : tcLib6.text.symbols = toStringSymbols nonZeroLengthCharSyms := rfl
theorem nonZeroLengthSyms_fresh : allFreshCharSymbols nonZeroLengthCharSyms = true := by decide
gen_placed_fnOffs tcPC6 tcLib6 nonZeroLengthCharSyms nonZeroLengthSyms_eq nonZeroLengthSyms_fresh

arm64_proof_prelude

theorem nonZeroLength_placed [RlpTierCPlaced] (value : BitVec 64) :
    let prog := tcPC6.rebase tcPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_nonzero_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl (fun _ => [(.x0, value)])
          [] [] (fun _ => (nonZeroU64Length value.toNat, [])))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, value)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil,
    pointsToBytes_nil, emp_sepConj]
  by_cases hz : value.toNat = 0
  · simp only [nonZeroU64Length, hz, ↓reduceIte, tierCFailure]
    wp_steps
    wp_done
  · simp only [nonZeroU64Length, hz, ↓reduceIte]
    by_cases hs : value.toNat < 128
    · rw [u64Length_short _ hs]
      wp_steps
      wp_done
    · have hl : value.toNat.log2 < 64 := (Nat.log2_lt hz).2 value.isLt
      have hshift := clz_bytes value hz
      rw [u64Length_long value (by omega)]
      wp_steps
      wp_done

theorem nonZeroLength_ok : LengthNonZeroU64Correct := by
  intro value
  refine ⟨by decide, 6, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := nonZeroLength_placed value
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_length_nonzero_u64" = tcPl6.base := by
    have hlook : lookupBlockSym "rlp_length_nonzero_u64" alloyRlpTierCMultiLib.blocks =
        some (6, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl6, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC6.rebase tcPl6.base (fun _ => none)) tcPl6.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl (fun _ => [(.x0, value)])
        [] [] (fun _ => (nonZeroU64Length value.toNat, []))))
  simpa only [Program.fnAddr_rebase, tcPC6_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
