module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.HeaderEncodeContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every representable length, flag and caller buffer, including short buffers. -/
theorem headerEncode_correct : HeaderEncodeCorrect := Proofs.headerEncode_ok

end CaseStudies.AlloyRlp
