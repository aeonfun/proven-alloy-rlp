module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U64EncodeContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All u64 values and initial buffers, including insufficient output capacity. -/
theorem u64Encode_correct : U64EncodeCorrect := Proofs.u64Encode_ok

end CaseStudies.AlloyRlp
