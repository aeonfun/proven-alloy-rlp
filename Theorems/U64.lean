module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U64Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual u64 decoder export. -/
theorem decodeU64_correct : DecodeU64Correct := Proofs.decodeU64_ok

end CaseStudies.AlloyRlp
