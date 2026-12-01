module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.DecodeAppendComplete

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj

/-- All-input correctness of decode_append::<u64> over the actual AArch64
code, including arbitrary existing vectors, repeated growth and partial
appends on error. The sole premise is the reviewed allocator contract. -/
theorem decodeAppendU64_correct : DecodeAppendU64Correct := by
  intro ctx hAlloc bytes old data capacity oldConsumed oldError
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.append_complete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_append mpl (hAllocUpstream mpl hp)) bytes old data capacity oldConsumed oldError

end CaseStudies.AlloyRlp
