module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.HeaderLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All 64-bit payload lengths and flags, without reading or writing memory. -/
theorem headerLength_correct : HeaderLengthCorrect := Proofs.headerLength_ok

end CaseStudies.AlloyRlp
