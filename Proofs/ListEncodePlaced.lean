module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel
public import CaseStudies.AlloyRlp.Proofs.ListModel
public import ProofLib.SepLogic.CFG

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 22 alloyRlpMultiLib RlpPlaced 132 rebase rho sub [0 → 524]
def listEncodeCharSyms := sym_chars_of% rlpProg22
theorem listEncodeSyms_eq : rlpLib22.text.symbols = toStringSymbols listEncodeCharSyms := rfl
theorem listEncodeSyms_fresh : allFreshCharSymbols listEncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC22 rlpLib22 listEncodeCharSyms listEncodeSyms_eq listEncodeSyms_fresh

theorem listEncode_memcpy_cross [RlpPlaced] :
    subroutine_ok (rlpPC22.rebase rlpPl22.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) :=
  rlp_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem listEncode_memcpy_address [RlpPlaced] :
    rlpPl22.ρ "memcpy" = rlpMpl.base 38 := by
  have h : lookupBlockSym "memcpy" alloyRlpMultiLib.blocks = some (38, 0) := by decide
  simp [rlpPl22, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem listEncode_memcpy_call [RlpPlaced] (off : BitVec 64) :
    rlpPl22.base + off + (rlpMpl.base 38 - rlpPl22.base - off) = rlpMpl.base 38 := by bv_lin

end CaseStudies.AlloyRlp.Proofs
