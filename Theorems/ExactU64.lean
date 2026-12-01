module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.ExactU64Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual exact-u64 decoder export. -/
theorem decodeExactU64_correct : DecodeExactU64Correct := Proofs.decodeExactU64_ok

end CaseStudies.AlloyRlp
