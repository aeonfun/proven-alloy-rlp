module

public import CaseStudies.AlloyRlp.Proofs.TierCMemcpy
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel
public import CaseStudies.AlloyRlp.Proofs.ListModel
public import ProofLib.SepLogic.CFG

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 2 alloyRlpTierCMultiLib RlpTierCPlaced 132 rebase rho sub [0 → 524]
def listEncodeCharSyms := sym_chars_of% tcProg2
theorem listEncodeSyms_eq : tcLib2.text.symbols = toStringSymbols listEncodeCharSyms := rfl
theorem listEncodeSyms_fresh : allFreshCharSymbols listEncodeCharSyms = true := by decide
gen_placed_fnOffs tcPC2 tcLib2 listEncodeCharSyms listEncodeSyms_eq listEncodeSyms_fresh

theorem listEncode_memcpy_cross [RlpTierCPlaced] :
    subroutine_ok (tcPC2.rebase tcPl2.base (fun _ => none)) (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec) :=
  tc_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem listEncode_memcpy_address [RlpTierCPlaced] :
    tcPl2.ρ "memcpy" = tcMpl.base 12 := by
  have h : lookupBlockSym "memcpy" alloyRlpTierCMultiLib.blocks = some (12, 0) := by decide
  simp [tcPl2, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem listEncode_memcpy_call [RlpTierCPlaced] (off : BitVec 64) :
    tcPl2.base + off + (tcMpl.base 12 - tcPl2.base - off) = tcMpl.base 12 := by bv_lin

def iterCallSpec (mpl : MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64))
    (input initial : List UInt8) (result : Nat × List UInt8)
    (extra : Prop := True) (inputAlign outputAlign : Nat := 1) : Spec CallMemory :=
  tierCCallSpec mpl args input initial (fun _ => result) extra inputAlign outputAlign

end CaseStudies.AlloyRlp.Proofs.Iter
