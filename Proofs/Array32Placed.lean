module

public import CaseStudies.AlloyRlp.Proofs.Array20Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 2 alloyRlpMultiLib RlpPlaced 119 rebase rho sub [0 → 472]
gen_block_fetches rlp 10 alloyRlpMultiLib RlpPlaced 45 rebase rho sub [0 → 176]

def array32SlowCharSyms := sym_chars_of% rlpProg2
theorem array32SlowSyms_eq : rlpLib2.text.symbols = toStringSymbols array32SlowCharSyms := rfl
theorem array32SlowSyms_fresh : allFreshCharSymbols array32SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC2 rlpLib2 array32SlowCharSyms array32SlowSyms_eq array32SlowSyms_fresh

def array32CharSyms := sym_chars_of% rlpProg10
theorem array32Syms_eq : rlpLib10.text.symbols = toStringSymbols array32CharSyms := rfl
theorem array32Syms_fresh : allFreshCharSymbols array32CharSyms = true := by decide
gen_placed_fnOffs rlpPC10 rlpLib10 array32CharSyms array32Syms_eq array32Syms_fresh

@[simp, arm64_norm, wp_norm] theorem array32Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_array_slow::<32>" = rlpPl2.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_array_slow::<32>"
      alloyRlpMultiLib.blocks = some (2, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl2]

@[simp, arm64_norm, wp_norm] theorem array32_table_address [RlpPlaced] :
    rlpPl10.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
