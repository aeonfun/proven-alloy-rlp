module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.RlpNew

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- The first outer list only, with arbitrary opaque payload and trailing bytes. -/
theorem rlpNew_correct : RlpNewCorrect := Proofs.TCNew.rlpNew_ok

end CaseStudies.AlloyRlp
