module

public import CaseStudies.AlloyRlp.Proofs.U8Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 5 alloyRlpMultiLib RlpPlaced 144 rebase rho sub [0 → 572]
gen_block_fetches rlp 15 alloyRlpMultiLib RlpPlaced 90 rebase rho sub [0 → 356]

def u16SlowCharSyms := sym_chars_of% rlpProg5
theorem u16SlowSyms_eq : rlpLib5.text.symbols = toStringSymbols u16SlowCharSyms := rfl
theorem u16SlowSyms_fresh : allFreshCharSymbols u16SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC5 rlpLib5 u16SlowCharSyms u16SlowSyms_eq u16SlowSyms_fresh

def u16CharSyms := sym_chars_of% rlpProg15
theorem u16Syms_eq : rlpLib15.text.symbols = toStringSymbols u16CharSyms := rfl
theorem u16Syms_fresh : allFreshCharSymbols u16CharSyms = true := by decide
gen_placed_fnOffs rlpPC15 rlpLib15 u16CharSyms u16Syms_eq u16Syms_fresh

@[simp, arm64_norm, wp_norm] theorem u16Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<2>" = rlpPl5.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<2>"
      alloyRlpMultiLib.blocks = some (5, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl5]

@[simp, arm64_norm, wp_norm] theorem u16_table_address [RlpPlaced] :
    rlpPl15.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
