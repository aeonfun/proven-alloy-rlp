module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.HeaderRawCallResources
import CaseStudies.AlloyRlp.Proofs.HeaderRawComplete

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj

/-- All-input correctness of the actual Header::decode_raw machine code
against the unchanged reviewed heap contract. The real allocator interface
is expressed in Spec vocabulary; its placement-indexed contract is the sole
premise. Both descriptor allocations, every parser loop, cleanup and physical
OOM exclusion are proved over the extracted program. -/
theorem headerDecodeRaw_correct : HeaderDecodeRawCorrect := by
  intro ctx hAlloc bytes initial
  exact Proofs.Raw.raw_decode_complete_call_resources ctx bytes initial
    (Proofs.Raw.raw_decode_complete ctx hAlloc bytes initial)

end CaseStudies.AlloyRlp
