module

public import CaseStudies.AlloyRlp.Proofs.TierCUtf8
public import CaseStudies.AlloyRlp.Proofs.Utf8Model
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def tcStrDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpTierCData.take 6).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCMultiLib.patchedData mpl d))

theorem tc_str_data (mpl : MultiPlacement) :
    alloyRlpTierCMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "core:.rodata..Lanon.208")
        VerifiedLibraries.RustStd.corePlacedData1 ∗ tcStrDataFrame mpl := by
  have ht : alloyRlpTierCPlacedData6 = VerifiedLibraries.RustStd.corePlacedData1 := by decide
  simp only [MultiPlacedLib.dataInit, alloyRlpTierCMultiLib, alloyRlpTierCData,
    List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, sepAll, tcStrDataFrame,
    ↓reduceIte]
  change (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ pointsToBytesRO _ alloyRlpTierCPlacedData6) = _
  rw [ht]
  ac_rfl

theorem tc_sret_region (p : BitVec 64) :
    memRegion p 24 =
      ∃∗ b18 : BitVec 16, ∃∗ b20 : BitVec 32,
        memRegion p 18 ∗ ((p + 18#64) ↦₁₆ b18) ∗ ((p + 20#64) ↦₃₂ b20) := by
  rw [memRegion_split p 18 6 (by decide), memRegion_split (p + 18#64) 2 4 (by decide),
    show p + 18#64 + BitVec.ofNat 64 2 = p + 20#64 by bv_lin,
    memRegion_two, memRegion_four]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.antisymm
  · apply Entails.sepExists_elim; intro b20
    apply Entails.sepExists_elim; intro b18
    apply Entails.sepExists_right b18
    apply Entails.sepExists_right b20
    sep_entail
  · apply Entails.sepExists_elim; intro b18
    apply Entails.sepExists_elim; intro b20
    apply Entails.sepExists_right b20
    apply Entails.sepExists_right b18
    sep_entail

theorem tc_str_error_len_region (p : BitVec 64) (len : Option (BitVec 8)) :
    VerifiedLibraries.RustStd.utf8ErrorLenAt p len ⊢ memRegion p 2 := by
  cases len with
  | none =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt, sepExists_sepConj_right]
    apply Entails.sepExists_elim; intro pad
    sep_entail
  | some len =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt]
    sep_entail

@[simp, arm64_norm, wp_norm] theorem tc_utf8_address [RlpTierCPlaced] (i : Nat) :
    (alloyRlpTierCMultiLib.blockPlacement tcMpl i).ρ
      "core::str::converts::from_utf8" = TierCUtf8.fuPl1.base := by
  have h : lookupBlockSym "core::str::converts::from_utf8"
      alloyRlpTierCMultiLib.blocks = some (13, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, TierCUtf8.fuPl1]

@[simp, arm64_norm, wp_norm] theorem tc_utf8_entry [RlpTierCPlaced] :
    alloyRlpTierCMultiLib.fnAddr tcMpl VerifiedLibraries.RustStd.coreFromUtf8Sym =
      TierCUtf8.fuPl1.base := by
  change tcMpl.base 13 + 0#64 = tcMpl.base 13
  bv_lin

end CaseStudies.AlloyRlp.Proofs
