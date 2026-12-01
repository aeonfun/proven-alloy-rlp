module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The same raw return contract with an independently supplied resource
predicate. The original rawSpec retains its exact definition and type. -/
abbrev rawResourceSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (bytes initial : List UInt8) (r : RawResult)
    (resources : HeapContext → Nat → State → Prop) : Spec CallMemory :=
  tierCHeapCallSpec mpl h bytes.length 56 (decoderArgs bytes)
    (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
    (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => inputBytes m.input bytes ∗
      tierCRawOutput h bytes.length m.output r budget) r.error resources

end CaseStudies.AlloyRlp.Proofs.Raw
