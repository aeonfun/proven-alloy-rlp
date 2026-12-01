module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the distinct Tier C Vec<u64>
decoder against the unchanged reviewed fresh-vector contract. Real scalar
parsing, vector growth and complete returns are proved over extracted code;
the single allocator premise supplies stock free for malformed payloads. -/
theorem tierCDecodeVecU64_correct : TierCDecodeVecU64Correct := by
  intro ctx hAlloc bytes initial
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.tierCVecU64_decode_concrete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAllocUpstream mpl hp)) bytes initial

end CaseStudies.AlloyRlp
