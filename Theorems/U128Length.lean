module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U128Length

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All low/high word pairs have the exact canonical encoding length. -/
theorem u128Length_correct : U128LengthCorrect := Proofs.u128Length_ok

end CaseStudies.AlloyRlp
