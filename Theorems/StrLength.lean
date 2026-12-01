module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.StrLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All raw byte inputs, including every invalid UTF-8 sequence. -/
theorem strLength_correct : LengthStrCorrect := Proofs.strLength_ok

end CaseStudies.AlloyRlp
