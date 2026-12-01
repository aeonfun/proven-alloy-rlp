module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.U32Contract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual u32 decoder export. -/
theorem decodeU32_correct : DecodeU32Correct := Proofs.decodeU32_ok

end CaseStudies.AlloyRlp
