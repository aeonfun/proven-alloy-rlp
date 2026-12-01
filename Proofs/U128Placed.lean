module

public import CaseStudies.AlloyRlp.Proofs.U64Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 3 alloyRlpMultiLib RlpPlaced 154 rebase rho sub [0 → 612]
gen_block_fetches rlp 14 alloyRlpMultiLib RlpPlaced 100 rebase rho sub [0 → 396]

def u128SlowCharSyms := sym_chars_of% rlpProg3
theorem u128SlowSyms_eq : rlpLib3.text.symbols = toStringSymbols u128SlowCharSyms := rfl
theorem u128SlowSyms_fresh : allFreshCharSymbols u128SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC3 rlpLib3 u128SlowCharSyms u128SlowSyms_eq u128SlowSyms_fresh

def u128CharSyms := sym_chars_of% rlpProg14
theorem u128Syms_eq : rlpLib14.text.symbols = toStringSymbols u128CharSyms := rfl
theorem u128Syms_fresh : allFreshCharSymbols u128CharSyms = true := by decide
gen_placed_fnOffs rlpPC14 rlpLib14 u128CharSyms u128Syms_eq u128Syms_fresh

@[simp, arm64_norm, wp_norm] theorem u128Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<16>" = rlpPl3.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<16>"
      alloyRlpMultiLib.blocks = some (3, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl3]

@[simp, arm64_norm, wp_norm] theorem u128_table_address [RlpPlaced] :
    rlpPl14.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
