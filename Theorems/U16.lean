module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U16Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual u16 decoder export. -/
theorem decodeU16_correct : DecodeU16Correct := Proofs.decodeU16_ok

end CaseStudies.AlloyRlp
