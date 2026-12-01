module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.BoolEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every 64-bit flag and arbitrary caller buffer, with exact suffix preservation. -/
theorem boolEncode_correct : BoolEncodeCorrect := Proofs.boolEncode_ok

end CaseStudies.AlloyRlp
