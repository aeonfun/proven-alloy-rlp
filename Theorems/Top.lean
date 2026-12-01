module

public import CaseStudies.AlloyRlp.Spec.Top
import CaseStudies.AlloyRlp.Proofs.Top

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- The actual placed AArch64 code terminates, preserves read-only input and
arbitrary disjoint frames, and returns exactly the independent RLP model. -/
theorem headerDecode_correct : HeaderDecodeCorrect :=
  Proofs.headerDecode_ok

/-- Empty input is included in the all-buffer theorem. -/
theorem headerDecodeEmpty_correct : HeaderDecodeEmptyCorrect :=
  Proofs.headerDecodeEmpty_ok

end CaseStudies.AlloyRlp
