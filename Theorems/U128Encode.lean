module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U128EncodeContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All 128-bit values and caller buffers, with exact canonical bytes and suffixes. -/
theorem u128Encode_correct : U128EncodeCorrect := Proofs.u128Encode_ok

end CaseStudies.AlloyRlp
