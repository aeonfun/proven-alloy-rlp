module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual Vec<Vec<u8>>
encoder against its unchanged reviewed contract. All stock malloc bodies are
proved from reviewed resources; the sole allocator premise supplies the final
temporary frees. -/
theorem encodeVecVecU8_correct : EncodeVecVecU8Correct := by
  intro ctx hAlloc values ptrs initial
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.nestedVec_encode_concrete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAllocUpstream mpl hp)) values ptrs initial

end CaseStudies.AlloyRlp
