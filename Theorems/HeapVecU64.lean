module

public import CaseStudies.AlloyRlp.Spec.TierBTarget
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierBVectorExports

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64.Obj

/-- All-input correctness under the unchanged Tier B resource precondition.
The concrete allocator execution excludes terminal OOM through every vector
growth and cleanup path. The guarded allocator parameter is retained. -/
theorem decodeVecU64_correct : DecodeVecU64Correct := by
  intro ctx _hAlloc bytes initial
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.heapVecU64_noOom ctx bytes initial

end CaseStudies.AlloyRlp
