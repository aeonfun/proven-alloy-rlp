module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.BytesEncodeContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- Every binary byte string and initial buffer, including unchanged short buffers. -/
theorem bytesEncode_correct : BytesEncodeCorrect := Proofs.bytesEncode_ok

end CaseStudies.AlloyRlp
