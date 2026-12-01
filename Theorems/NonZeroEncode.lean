module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.NonZeroEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every raw value and initial buffer, including zero and insufficient capacity. -/
theorem nonZeroEncode_correct : EncodeNonZeroU64Correct := Proofs.nonZeroEncode_ok

end CaseStudies.AlloyRlp
