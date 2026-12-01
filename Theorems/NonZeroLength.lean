module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.NonZeroLength

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All raw u64 values, including the rejected zero adapter input. -/
theorem nonZeroLength_correct : LengthNonZeroU64Correct := Proofs.nonZeroLength_ok

end CaseStudies.AlloyRlp
