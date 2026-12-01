module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.BoolContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input correctness of the actual bool export, including the outlined
integer decoder, its error table, and arbitrary initialized output contents. -/
theorem decodeBool_correct : DecodeBoolCorrect := Proofs.decodeBool_ok

end CaseStudies.AlloyRlp
