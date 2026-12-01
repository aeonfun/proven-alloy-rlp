module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.StrEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every binary input and initial output, with transactional adapter failures. -/
theorem strEncode_correct : EncodeStrCorrect := Proofs.strEncode_ok

end CaseStudies.AlloyRlp
