module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U8Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual u8 decoder export. -/
theorem decodeU8_correct : DecodeU8Correct := Proofs.decodeU8_ok

end CaseStudies.AlloyRlp
