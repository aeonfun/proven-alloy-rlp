module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

class NonZeroPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpTierCMultiLib.Placeable mpl

abbrev nzMpl [NonZeroPlaced] := NonZeroPlaced.mpl

gen_block_fetches nz 0 alloyRlpTierCMultiLib NonZeroPlaced 142 rebase rho sub [0 → 564]
gen_block_fetches nz 1 alloyRlpTierCMultiLib NonZeroPlaced 97 rebase rho sub [0 → 384]

def nzSlowCharSyms := sym_chars_of% nzProg0
theorem nzSlowSyms_eq : nzLib0.text.symbols = toStringSymbols nzSlowCharSyms := rfl
theorem nzSlowSyms_fresh : allFreshCharSymbols nzSlowCharSyms = true := by decide
gen_placed_fnOffs nzPC0 nzLib0 nzSlowCharSyms nzSlowSyms_eq nzSlowSyms_fresh

def nzCharSyms := sym_chars_of% nzProg1
theorem nzSyms_eq : nzLib1.text.symbols = toStringSymbols nzCharSyms := rfl
theorem nzSyms_fresh : allFreshCharSymbols nzCharSyms = true := by decide
gen_placed_fnOffs nzPC1 nzLib1 nzCharSyms nzSyms_eq nzSyms_fresh

@[simp, arm64_norm, wp_norm] theorem nzSlow_address [NonZeroPlaced] (i : Nat) :
    (alloyRlpTierCMultiLib.blockPlacement nzMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<8>" = nzPl0.base := by
  have h : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpTierCMultiLib.blocks = some (0, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, nzPl0]

def nzDataFrame (mpl : MultiPlacement) : SepProp :=
  pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata.rlp_new") alloyRlpTierCPlacedData0 ∗
  sepAll ((alloyRlpTierCData.drop 2).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCMultiLib.patchedData mpl d))

theorem nz_data (mpl : MultiPlacement) :
    alloyRlpTierCMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_nonzero_u64")
        alloyRlpTierCPlacedData1 ∗ nzDataFrame mpl := by
  change (_ ∗ (_ ∗ _)) = (_ ∗ (_ ∗ _))
  ac_rfl

@[simp, arm64_norm, wp_norm] theorem nz_table_address [NonZeroPlaced] :
    nzPl1.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_nonzero_u64" =
      nzMpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_nonzero_u64" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_nonzero_u64"
      alloyRlpTierCMultiLib.blocks = none := by decide
  simp [nzPl1, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem nz_table_length : alloyRlpTierCPlacedData1.length = 80 := by decide

end CaseStudies.AlloyRlp.Proofs
