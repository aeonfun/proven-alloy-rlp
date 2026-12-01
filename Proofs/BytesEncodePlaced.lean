module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 21 alloyRlpMultiLib RlpPlaced 85 rebase rho sub [0 → 336]
def bytesEncodeCharSyms := sym_chars_of% rlpProg21
theorem bytesEncodeSyms_eq : rlpLib21.text.symbols = toStringSymbols bytesEncodeCharSyms := rfl
theorem bytesEncodeSyms_fresh : allFreshCharSymbols bytesEncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC21 rlpLib21 bytesEncodeCharSyms bytesEncodeSyms_eq bytesEncodeSyms_fresh

theorem bytesEncode_memcpy_cross [RlpPlaced] :
    subroutine_ok (rlpPC21.rebase rlpPl21.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) :=
  rlp_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

theorem bytesEncode_memcpyRO_cross [RlpPlaced] :
    subroutine_ok (rlpPC21.rebase rlpPl21.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpyROSpec) := by
  have h := nonHeapMemcpyRO_ok_of_hasWords
    (alloyRlpMultiLib.blockProgram rlpMpl 38) (rlpMpl.base 38)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _)
    rlp_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem bytesEncode_memcpy_address [RlpPlaced] :
    rlpPl21.ρ "memcpy" = rlpMpl.base 38 := by
  have h : lookupBlockSym "memcpy" alloyRlpMultiLib.blocks = some (38, 0) := by decide
  simp [rlpPl21, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem bytesEncode_call [RlpPlaced] (off : BitVec 64) :
    rlpPl21.base + off + (rlpMpl.base 38 - rlpPl21.base - off) = rlpMpl.base 38 := by bv_lin

end CaseStudies.AlloyRlp.Proofs
