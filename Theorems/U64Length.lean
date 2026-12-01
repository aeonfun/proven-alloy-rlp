module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U64Length

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every u64 value has the exact canonical encoding length, without memory access. -/
theorem u64Length_correct : U64LengthCorrect := Proofs.u64Length_ok

end CaseStudies.AlloyRlp
