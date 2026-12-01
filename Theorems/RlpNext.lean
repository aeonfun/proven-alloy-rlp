module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.RlpNext

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every remaining payload, including empty, malformed and partly consumed streams. -/
theorem rlpGetNextU64_correct : RlpGetNextU64Correct := Proofs.TCNext.rlpGetNext_ok

end CaseStudies.AlloyRlp
