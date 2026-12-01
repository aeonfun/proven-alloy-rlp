module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.StrContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input correctness of string decoding, including the real readonly
UTF-8 validator, against the unchanged reviewed contract. -/
theorem headerDecodeStr_correct : HeaderDecodeStrCorrect :=
  Proofs.headerDecodeStr_ok

end CaseStudies.AlloyRlp
