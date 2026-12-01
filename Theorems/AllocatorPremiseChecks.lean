module

public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
public import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseChecks

/-! Sanity checks for both public allocator-premise guards. The countermodel
syntax expands to exactly `AllocatorEntry.freeOutOfRangePlacement`; the equality
`Proofs.PremiseChecks.countermodel_literal_eq` checks that expansion. Concrete
witnesses and their kernel-decided certificates live in Proofs to keep these
public statements within the unchanged trusted-closure rules. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open Proofs

theorem allocatorHeapGuard_nonempty : ∃ mpl, alloyRlpHeapMultiLib.Placeable mpl :=
  Proofs.PremiseChecks.allocatorHeapGuard_nonempty

theorem allocatorTierCGuard_nonempty : ∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl :=
  Proofs.PremiseChecks.allocatorTierCGuard_nonempty

theorem allocatorHeapGuard_excludes_countermodel :
    ¬ alloyRlpHeapMultiLib.Placeable freeOutOfRangePlacement% :=
  Proofs.PremiseChecks.allocatorHeapGuard_excludes_countermodel

theorem allocatorTierCGuard_excludes_countermodel :
    ¬ alloyRlpTierCHeapMultiLib.Placeable freeOutOfRangePlacement% :=
  Proofs.PremiseChecks.allocatorTierCGuard_excludes_countermodel

theorem allocatorHeapGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
      ((heapAllocatorSparsePlacement mpl).base 3)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 3))) :=
  Proofs.PremiseChecks.allocatorHeapGuard_free_ok hp γ

theorem allocatorTierCRawGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)) 3)
      ((heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)).base 3)
      (withStockCL (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl) heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl))))
          ((heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)).base 3))) :=
  Proofs.PremiseChecks.allocatorTierCRawGuard_free_ok hp γ

theorem allocatorTierCRawGuard_excludes_countermodel_image {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl ≠ freeOutOfRangePlacement% :=
  Proofs.PremiseChecks.allocatorTierCRawGuard_excludes_countermodel_image hp

end CaseStudies.AlloyRlp
