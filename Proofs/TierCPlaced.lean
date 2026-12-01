module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj

class RlpTierCPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpTierCMultiLib.Placeable mpl

abbrev tcMpl [RlpTierCPlaced] := RlpTierCPlaced.mpl

end CaseStudies.AlloyRlp.Proofs
