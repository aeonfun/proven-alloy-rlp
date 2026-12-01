module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 24 alloyRlpMultiLib RlpPlaced 58 rebase rho sub [0 → 228]
def u64EncodeCharSyms := sym_chars_of% rlpProg24
theorem u64EncodeSyms_eq : rlpLib24.text.symbols = toStringSymbols u64EncodeCharSyms := rfl
theorem u64EncodeSyms_fresh : allFreshCharSymbols u64EncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC24 rlpLib24 u64EncodeCharSyms u64EncodeSyms_eq u64EncodeSyms_fresh

theorem u64Encode_memcpy_cross [RlpPlaced] :
    subroutine_ok (rlpPC24.rebase rlpPl24.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) :=
  rlp_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem u64Encode_memcpy_address [RlpPlaced] :
    rlpPl24.ρ "memcpy" = rlpMpl.base 38 := by
  have h : lookupBlockSym "memcpy" alloyRlpMultiLib.blocks = some (38, 0) := by decide
  simp [rlpPl24, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
