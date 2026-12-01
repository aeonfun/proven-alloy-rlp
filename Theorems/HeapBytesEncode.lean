module

public import CaseStudies.AlloyRlp.Spec.TierBTarget
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierBNoOomExports

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64.Obj

/-- All-input correctness under the unchanged Tier B resource precondition.
The concrete allocator execution excludes terminal OOM. The existing guarded
allocator-bundle parameter is retained for compatibility. -/
theorem encodeBytesVec_correct : EncodeBytesVecCorrect := by
  intro ctx _hAlloc bytes initial
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.heapBytesEncode_noOom ctx bytes initial

end CaseStudies.AlloyRlp
