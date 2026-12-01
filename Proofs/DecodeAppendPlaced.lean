module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry
public import ProofLib.SepLogic.WP.StepsProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

abbrev tchMpl [RlpTierCHeapPlaced] := RlpTierCHeapPlaced.mpl

gen_block_fetches tch 0 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 203 rebase rho sub [0 → 808]
gen_block_fetches tch 11 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 63 rebase rho sub [0 → 248]

def appendCharSyms := sym_chars_of% tchProg0
theorem appendSyms_eq : tchLib0.text.symbols = toStringSymbols appendCharSyms := rfl
theorem appendSyms_fresh : allFreshCharSymbols appendCharSyms = true := by decide
gen_placed_fnOffs tchPC0 tchLib0 appendCharSyms appendSyms_eq appendSyms_fresh

def appendExportCharSyms := sym_chars_of% tchProg11
theorem appendExportSyms_eq : tchLib11.text.symbols = toStringSymbols appendExportCharSyms := rfl
theorem appendExportSyms_fresh : allFreshCharSymbols appendExportCharSyms = true := by decide
gen_placed_fnOffs tchPC11 tchLib11 appendExportCharSyms appendExportSyms_eq appendExportSyms_fresh

@[simp, arm64_norm, wp_norm] theorem decodeAppend_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement tchMpl i).ρ
      "alloy_rlp::decode::decode_append::<u64>" = tchPl0.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_append::<u64>"
      alloyRlpTierCHeapMultiLib.blocks = some (0, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, tchPl0]

end CaseStudies.AlloyRlp.Proofs
