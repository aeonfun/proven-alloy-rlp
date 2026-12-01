module

public import CaseStudies.AlloyRlp.Proofs.U64Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 1 alloyRlpMultiLib RlpPlaced 120 rebase rho sub [0 → 476]
gen_block_fetches rlp 9 alloyRlpMultiLib RlpPlaced 48 rebase rho sub [0 → 188]

def array20SlowCharSyms := sym_chars_of% rlpProg1
theorem array20SlowSyms_eq : rlpLib1.text.symbols = toStringSymbols array20SlowCharSyms := rfl
theorem array20SlowSyms_fresh : allFreshCharSymbols array20SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC1 rlpLib1 array20SlowCharSyms array20SlowSyms_eq array20SlowSyms_fresh

def array20CharSyms := sym_chars_of% rlpProg9
theorem array20Syms_eq : rlpLib9.text.symbols = toStringSymbols array20CharSyms := rfl
theorem array20Syms_fresh : allFreshCharSymbols array20CharSyms = true := by decide
gen_placed_fnOffs rlpPC9 rlpLib9 array20CharSyms array20Syms_eq array20Syms_fresh

@[simp, arm64_norm, wp_norm] theorem array20Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_array_slow::<20>" = rlpPl1.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_array_slow::<20>"
      alloyRlpMultiLib.blocks = some (1, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl1]

@[simp, arm64_norm, wp_norm] theorem array20_table_address [RlpPlaced] :
    rlpPl9.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
