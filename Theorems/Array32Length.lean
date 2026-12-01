module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.Array32Length

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every 32-byte input has canonical encoded length 33, without memory access. -/
theorem array32Length_correct : Array32LengthCorrect := Proofs.array32Length_ok

end CaseStudies.AlloyRlp
