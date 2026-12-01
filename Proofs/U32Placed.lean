module

public import CaseStudies.AlloyRlp.Proofs.U16Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 6 alloyRlpMultiLib RlpPlaced 144 rebase rho sub [0 → 572]
gen_block_fetches rlp 16 alloyRlpMultiLib RlpPlaced 85 rebase rho sub [0 → 336]

def u32SlowCharSyms := sym_chars_of% rlpProg6
theorem u32SlowSyms_eq : rlpLib6.text.symbols = toStringSymbols u32SlowCharSyms := rfl
theorem u32SlowSyms_fresh : allFreshCharSymbols u32SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC6 rlpLib6 u32SlowCharSyms u32SlowSyms_eq u32SlowSyms_fresh

def u32CharSyms := sym_chars_of% rlpProg16
theorem u32Syms_eq : rlpLib16.text.symbols = toStringSymbols u32CharSyms := rfl
theorem u32Syms_fresh : allFreshCharSymbols u32CharSyms = true := by decide
gen_placed_fnOffs rlpPC16 rlpLib16 u32CharSyms u32Syms_eq u32Syms_fresh

@[simp, arm64_norm, wp_norm] theorem u32Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<4>" = rlpPl6.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<4>"
      alloyRlpMultiLib.blocks = some (6, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl6]

@[simp, arm64_norm, wp_norm] theorem u32_table_address [RlpPlaced] :
    rlpPl16.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl16, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
