module

public import CaseStudies.AlloyRlp.Proofs.TierCPlaced
public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNext
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

abbrev ntMpl [RlpTierCPlaced] := tcMpl
gen_block_fetches nt 0 alloyRlpTierCMultiLib RlpTierCPlaced 142 rebase rho sub [0 → 564]
gen_block_fetches nt 5 alloyRlpTierCMultiLib RlpTierCPlaced 97 rebase rho sub [0 → 384]

def slowCharSyms := sym_chars_of% ntProg0
theorem slowSyms_eq : ntLib0.text.symbols = toStringSymbols slowCharSyms := rfl
theorem slowSyms_fresh : allFreshCharSymbols slowCharSyms = true := by decide
gen_placed_fnOffs ntPC0 ntLib0 slowCharSyms slowSyms_eq slowSyms_fresh

def nextCharSyms := sym_chars_of% ntProg5
theorem nextSyms_eq : ntLib5.text.symbols = toStringSymbols nextCharSyms := rfl
theorem nextSyms_fresh : allFreshCharSymbols nextCharSyms = true := by decide
gen_placed_fnOffs ntPC5 ntLib5 nextCharSyms nextSyms_eq nextSyms_fresh

@[simp, arm64_norm, wp_norm] theorem slow_address [RlpTierCPlaced] :
    ntPl5.ρ "alloy_rlp::decode::decode_integer_slow::<8>" = ntPl0.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpTierCMultiLib.blocks = some (0, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, ntPl0, ntPl5]

@[simp, arm64_norm, wp_norm] theorem table_address [RlpTierCPlaced] :
    ntPl5.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_get_next_u64" =
      tcMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_get_next_u64" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_get_next_u64"
      alloyRlpTierCMultiLib.blocks = none := by decide
  simp [ntPl5, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs.TCNext
