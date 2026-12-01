module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.U128EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 23 alloyRlpMultiLib RlpPlaced 65 rebase rho sub [0 → 256]
def u128EncodeCharSyms := sym_chars_of% rlpProg23
theorem u128EncodeSyms_eq : rlpLib23.text.symbols = toStringSymbols u128EncodeCharSyms := rfl
theorem u128EncodeSyms_fresh : allFreshCharSymbols u128EncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC23 rlpLib23 u128EncodeCharSyms u128EncodeSyms_eq u128EncodeSyms_fresh

theorem u128Encode_memcpy_cross [RlpPlaced] :
    subroutine_ok (rlpPC23.rebase rlpPl23.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) :=
  rlp_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem u128Encode_memcpy_address [RlpPlaced] :
    rlpPl23.ρ "memcpy" = rlpMpl.base 38 := by
  have h : lookupBlockSym "memcpy" alloyRlpMultiLib.blocks = some (38, 0) := by decide
  simp [rlpPl23, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
