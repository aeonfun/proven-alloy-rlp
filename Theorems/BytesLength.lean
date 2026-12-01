module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.BytesLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Exact encoding length for every binary byte string, preserving read-only input. -/
theorem bytesLength_correct : BytesLengthCorrect := Proofs.bytesLength_ok

end CaseStudies.AlloyRlp
