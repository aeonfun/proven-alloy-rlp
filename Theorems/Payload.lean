module

public import CaseStudies.AlloyRlp.Spec.Contracts
import CaseStudies.AlloyRlp.Proofs.PayloadContract
import CaseStudies.AlloyRlp.Proofs.PayloadList

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual string-payload export.
The input is read-only; the result, unused stack and library data are exact. -/
theorem headerDecodeBytesString_correct : HeaderDecodeBytesStringCorrect :=
  Proofs.headerDecodeBytesString_ok

/-- The list variant checks the outer list header and returns its opaque
payload, preserving all input and arbitrary disjoint caller frames. -/
theorem headerDecodeBytesList_correct : HeaderDecodeBytesListCorrect :=
  Proofs.headerDecodeBytesList_ok

end CaseStudies.AlloyRlp
