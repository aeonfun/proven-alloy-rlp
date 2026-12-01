module

public import CaseStudies.AlloyRlp.Proofs.U32Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 7 alloyRlpMultiLib RlpPlaced 142 rebase rho sub [0 → 564]
gen_block_fetches rlp 0 alloyRlpMultiLib RlpPlaced 149 rebase rho sub [0 → 592]

def u64SlowCharSyms := sym_chars_of% rlpProg7
theorem u64SlowSyms_eq : rlpLib7.text.symbols = toStringSymbols u64SlowCharSyms := rfl
theorem u64SlowSyms_fresh : allFreshCharSymbols u64SlowCharSyms = true := by decide
gen_placed_fnOffs rlpPC7 rlpLib7 u64SlowCharSyms u64SlowSyms_eq u64SlowSyms_fresh

def u64CharSyms := sym_chars_of% rlpProg0
theorem u64Syms_eq : rlpLib0.text.symbols = toStringSymbols u64CharSyms := rfl
theorem u64Syms_fresh : allFreshCharSymbols u64CharSyms = true := by decide
gen_placed_fnOffs rlpPC0 rlpLib0 u64CharSyms u64Syms_eq u64Syms_fresh

@[simp, arm64_norm, wp_norm] theorem u64Slow_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<8>" = rlpPl7.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpMultiLib.blocks = some (7, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl7]

@[simp, arm64_norm, wp_norm] theorem u64_table_address [RlpPlaced] :
    rlpPl0.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl0, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]


gen_block_fetches rlp 17 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
def u64ExportCharSyms := sym_chars_of% rlpProg17
theorem u64ExportSyms_eq : rlpLib17.text.symbols = toStringSymbols u64ExportCharSyms := rfl
theorem u64ExportSyms_fresh : allFreshCharSymbols u64ExportCharSyms = true := by decide
gen_placed_fnOffs rlpPC17 rlpLib17 u64ExportCharSyms u64ExportSyms_eq u64ExportSyms_fresh

@[simp, arm64_norm, wp_norm] theorem u64Scalar_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "alloy_rlp_verified::tier_a::decode_scalar::<u64>" = rlpPl0.base := by
  have h : lookupBlockSym "alloy_rlp_verified::tier_a::decode_scalar::<u64>"
      alloyRlpMultiLib.blocks = some (0, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, rlpPl0]

end CaseStudies.AlloyRlp.Proofs
