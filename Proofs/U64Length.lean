module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 35 alloyRlpMultiLib RlpPlaced 6 rebase rho sub [0 → 20]
def u64LengthCharSyms := sym_chars_of% rlpProg35
theorem u64LengthSyms_eq : rlpLib35.text.symbols = toStringSymbols u64LengthCharSyms := rfl
theorem u64LengthSyms_fresh : allFreshCharSymbols u64LengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC35 rlpLib35 u64LengthCharSyms u64LengthSyms_eq u64LengthSyms_fresh

arm64_proof_prelude

theorem u64Length_placed [RlpPlaced] (value : BitVec 64) :
    let prog := rlpPC35.rebase rlpPl35.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (lengthSpec rlpMpl [(.x0, value)] (u64Length value.toNat))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, value)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil,
    pointsToBytes_nil, emp_sepConj]
  by_cases hs : value.toNat < 128
  · rw [u64Length_short _ hs]
    wp_steps
    wp_done
  · have hn : value.toNat ≠ 0 := by omega
    have hl : value.toNat.log2 < 64 := (Nat.log2_lt hn).2 value.isLt
    have hshift := clz_bytes value hn
    rw [u64Length_long value (by omega)]
    wp_steps
    wp_done

theorem u64Length_ok : U64LengthCorrect := by
  intro value
  refine ⟨by decide, 35, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := u64Length_placed value
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_length_u64" = rlpPl35.base := by
    have hlook : lookupBlockSym "rlp_length_u64" alloyRlpMultiLib.blocks = some (35, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl35, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC35.rebase rlpPl35.base (fun _ => none)) rlpPl35.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (lengthSpec rlpMpl [(.x0, value)] (u64Length value.toNat)))
  simpa only [Program.fnAddr_rebase, rlpPC35_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
