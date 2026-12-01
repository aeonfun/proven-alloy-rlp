module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of Vec<u64>::length with a
linear resource reserve and the original exact return and ownership clauses.
The actual temporary malloc is funded; the allocator premise supplies free. -/
theorem lengthVecU64_correct : LengthVecU64Correct := by
  intro ctx hAlloc values
  exact Proofs.tierCVecU64_length_concrete ctx
    (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAlloc mpl hp)) values

end CaseStudies.AlloyRlp
