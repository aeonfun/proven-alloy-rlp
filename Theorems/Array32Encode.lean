module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.Array32Encode

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every 32-byte value and initial output, with unchanged insufficient buffers. -/
theorem array32Encode_correct : Array32EncodeCorrect := Proofs.array32Encode_ok

end CaseStudies.AlloyRlp
