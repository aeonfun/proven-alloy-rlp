module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.Array32Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual array32 decoder export. -/
theorem decodeArray32_correct : DecodeArray32Correct := Proofs.decodeArray32_ok

end CaseStudies.AlloyRlp
