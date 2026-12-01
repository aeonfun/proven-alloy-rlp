module

public import CaseStudies.AlloyRlp.Proofs.Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 4 alloyRlpMultiLib RlpPlaced 104 rebase rho sub [0 → 412]
gen_block_fetches rlp 11 alloyRlpMultiLib RlpPlaced 85 rebase rho sub [0 → 336]

def u8SlowCharSyms := sym_chars_of% rlpProg4
theorem u8SlowSyms_eq : rlpLib4.text.symbols = toStringSymbols u8SlowCharSyms := rfl
theorem u8SlowSyms_fresh : allFreshCharSymbols u8SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC4 rlpLib4 u8SlowCharSyms u8SlowSyms_eq u8SlowSyms_fresh

def boolCharSyms := sym_chars_of% rlpProg11
theorem boolSyms_eq : rlpLib11.text.symbols = toStringSymbols boolCharSyms := rfl
theorem boolSyms_fresh : allFreshCharSymbols boolCharSyms = true := by decide
gen_placed_fnOffs rlpPC11 rlpLib11 boolCharSyms boolSyms_eq boolSyms_fresh

@[simp, arm64_norm, wp_norm] theorem u8Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<1>" = rlpPl4.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<1>"
      alloyRlpMultiLib.blocks = some (4, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl4]

end CaseStudies.AlloyRlp.Proofs
