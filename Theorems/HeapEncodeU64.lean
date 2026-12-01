module

public import CaseStudies.AlloyRlp.Spec.TierBTarget
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierBNoOomExports

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj

/-- All-input correctness under the unchanged Tier B resource precondition.
The concrete allocator execution excludes terminal OOM. The existing guarded
allocator-bundle parameter is retained for compatibility. -/
theorem encodeU64Vec_correct : EncodeU64VecCorrect := by
  intro ctx _hAlloc value initial
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.heapEncodeU64_noOom ctx value initial

end CaseStudies.AlloyRlp
