module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.Array20Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual array20 decoder export. -/
theorem decodeArray20_correct : DecodeArray20Correct := Proofs.decodeArray20_ok

end CaseStudies.AlloyRlp
