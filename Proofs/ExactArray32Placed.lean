module

public import CaseStudies.AlloyRlp.Proofs.Array32Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 12 alloyRlpMultiLib RlpPlaced 77 rebase rho sub [0 → 304]
def exactArray32CharSyms := sym_chars_of% rlpProg12
theorem exactArray32Syms_eq : rlpLib12.text.symbols = toStringSymbols exactArray32CharSyms := rfl
theorem exactArray32Syms_fresh : allFreshCharSymbols exactArray32CharSyms = true := by decide
gen_placed_fnOffs rlpPC12 rlpLib12 exactArray32CharSyms exactArray32Syms_eq exactArray32Syms_fresh

@[simp, arm64_norm, wp_norm] theorem exactArray32_table_address [RlpPlaced] :
    rlpPl12.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" =
      rlpMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8"
      alloyRlpMultiLib.blocks = none := by decide
  simp [rlpPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
