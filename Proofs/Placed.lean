module

public import CaseStudies.AlloyRlp.Spec.Contracts
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

attribute [simp, arm64_norm, wp_norm] NonHeapProcPreserved

class RlpPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpMultiLib.Placeable mpl

abbrev rlpMpl [RlpPlaced] := RlpPlaced.mpl

gen_block_fetches rlp 8 alloyRlpMultiLib RlpPlaced 98 rebase rho sub [0 → 388]
gen_block_fetches rlp 26 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
gen_block_fetches rlp 27 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
gen_block_fetches rlp 28 alloyRlpMultiLib RlpPlaced 123 rebase rho sub [0 → 488]

def strCharSyms := sym_chars_of% rlpProg28
theorem strSyms_eq : rlpLib28.text.symbols = toStringSymbols strCharSyms := rfl
theorem strSyms_fresh : allFreshCharSymbols strCharSyms = true := by decide
gen_placed_fnOffs rlpPC28 rlpLib28 strCharSyms strSyms_eq strSyms_fresh

def payloadCharSyms := sym_chars_of% rlpProg8
theorem payloadSyms_eq : rlpLib8.text.symbols = toStringSymbols payloadCharSyms := rfl
theorem payloadSyms_fresh : allFreshCharSymbols payloadCharSyms = true := by decide
gen_placed_fnOffs rlpPC8 rlpLib8 payloadCharSyms payloadSyms_eq payloadSyms_fresh

def stringCharSyms := sym_chars_of% rlpProg27
theorem stringSyms_eq : rlpLib27.text.symbols = toStringSymbols stringCharSyms := rfl
theorem stringSyms_fresh : allFreshCharSymbols stringCharSyms = true := by decide
gen_placed_fnOffs rlpPC27 rlpLib27 stringCharSyms stringSyms_eq stringSyms_fresh

@[simp, arm64_norm, wp_norm] theorem payload_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp_verified::tier_a::decode_payload" = rlpPl8.base := by
  have h : lookupBlockSym "alloy_rlp_verified::tier_a::decode_payload"
      alloyRlpMultiLib.blocks = some (8, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl8]

end CaseStudies.AlloyRlp.Proofs
