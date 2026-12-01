module

public import CaseStudies.AlloyRlp.Spec.TierCContracts
import CaseStudies.AlloyRlp.Proofs.NonZeroContract

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual NonZeroU64 decoder.
Canonical zero is error 13; malformed values retain the reviewed u64 errors. -/
theorem decodeNonZeroU64_correct : DecodeNonZeroU64Correct := Proofs.decodeNonZeroU64_ok

end CaseStudies.AlloyRlp
