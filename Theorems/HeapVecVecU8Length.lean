module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.NestedVecLengthConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of Vec<Vec<u8>>::length against
the unchanged reviewed contract. Every stock malloc body is funded from its
reviewed resources; only final temporary frees use the sole allocator premise. -/
theorem lengthVecVecU8_correct : LengthVecVecU8Correct := by
  intro ctx hAlloc values ptrs
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.nestedVec_length_concrete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAllocUpstream mpl hp)) values ptrs

end CaseStudies.AlloyRlp
