module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the real Vec<u64> encoder
against its unchanged reviewed contract. Both stock malloc bodies are proved
with funding derived from that contract. The single allocator premise is
used for the final temporary free. -/
theorem encodeVecU64_correct : EncodeVecU64Correct := by
  intro ctx hAlloc values initial
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.tierCVecU64_encode_concrete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAllocUpstream mpl hp)) values initial

end CaseStudies.AlloyRlp
