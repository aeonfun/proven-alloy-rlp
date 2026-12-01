module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.IterEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Arbitrary u64 iterators and initial buffers, including both length passes. -/
theorem iterEncode_correct : EncodeIterU64Correct := Proofs.Iter.listEncode_ok

end CaseStudies.AlloyRlp
