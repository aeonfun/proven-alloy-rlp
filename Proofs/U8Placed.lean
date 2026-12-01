module

public import CaseStudies.AlloyRlp.Proofs.ScalarPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 18 alloyRlpMultiLib RlpPlaced 67 rebase rho sub [0 → 264]

def u8CharSyms := sym_chars_of% rlpProg18
theorem u8Syms_eq : rlpLib18.text.symbols = toStringSymbols u8CharSyms := rfl
theorem u8Syms_fresh : allFreshCharSymbols u8CharSyms = true := by decide
gen_placed_fnOffs rlpPC18 rlpLib18 u8CharSyms u8Syms_eq u8Syms_fresh

@[simp, arm64_norm, wp_norm] theorem u8_table_address [RlpPlaced] :
    rlpPl18.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl18, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
