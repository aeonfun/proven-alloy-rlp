module

public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorContractProved

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64.Obj

/-- The reviewed allocator contract is proved at every valid Heap placement. -/
theorem allocatorContract_of_placeable :
    ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl :=
  Proofs.allocatorContract_of_placeable

/-- The reviewed raw allocator contract is proved at every valid Tier C placement. -/
theorem allocatorContract_of_tierC_placeable :
    ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl →
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl) :=
  Proofs.allocatorContract_of_tierC_placeable

end CaseStudies.AlloyRlp
