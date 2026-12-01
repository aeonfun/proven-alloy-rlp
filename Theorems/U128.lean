module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U128Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual u128 decoder export. -/
theorem decodeU128_correct : DecodeU128Correct := Proofs.decodeU128_ok

end CaseStudies.AlloyRlp
