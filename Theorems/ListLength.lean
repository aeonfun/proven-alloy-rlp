module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.ListLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Canonical list length for every little-endian u64 slice, with read-only input. -/
theorem listLengthU64_correct : ListLengthU64Correct := Proofs.listLength_ok

end CaseStudies.AlloyRlp
