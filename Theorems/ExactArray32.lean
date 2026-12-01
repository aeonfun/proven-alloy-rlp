module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.ExactArray32Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the exact array32 decoder export. -/
theorem decodeExactArray32_correct : DecodeExactArray32Correct := Proofs.decodeExactArray32_ok

end CaseStudies.AlloyRlp
