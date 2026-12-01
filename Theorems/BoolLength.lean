module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.BoolLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Boolean encoding has length one for every ABI flag, with no memory access. -/
theorem boolLength_correct : BoolLengthCorrect := Proofs.boolLength_ok

end CaseStudies.AlloyRlp
