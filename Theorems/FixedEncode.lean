module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.FixedEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every raw value and initial buffer, including zero and insufficient capacity. -/
theorem fixedEncode_correct : EncodeFixedSizeU64Correct := Proofs.fixedEncode_ok

end CaseStudies.AlloyRlp
