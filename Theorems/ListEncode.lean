module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.ListEncode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Canonical list encoding for every u64 slice and initialized output buffer. -/
theorem encodeListU64_correct : EncodeListU64Correct := Proofs.listEncode_ok

end CaseStudies.AlloyRlp
