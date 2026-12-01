import CaseStudies.AlloyRlp.Testing.StaleTierBTargets
import CaseStudies.AlloyRlp.Testing.StaleAllocatorEntryCountermodel

namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs VerifiedLibraries.Mallocng.Proofs

theorem decodeVecU8_target_body_eq (h : HeapContext) (bytes initial : List UInt8) :
    (fun mpl => heapCallSpec mpl h (decoderArgs bytes) bytes initial 1
        (decodeVecU8Result bytes)) =
      (fun mpl => heapCallSpec mpl h (decoderArgs bytes) bytes initial 1
        (decodeVecU8Result bytes)) := rfl

theorem heapTopFacts_unsat_at_image {mpl : MultiPlacement} {m : Memory}
    (hP : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (hQ : mallocngLib.CodeLoaded (heapAllocatorSparsePlacement mpl) m) : False :=
  heapAllocator_stock_codeLoaded_unsat hP hQ

/-- The historical concrete target was vacuous: its unguarded premise is false. -/
theorem staleDecodeVecU8CorrectConcrete_vacuous : Testing.StaleDecodeVecU8CorrectConcrete := by
  intro hAlloc
  exact (AllocatorEntry.allocatorContract_not_forall hAlloc).elim

end CaseStudies.AlloyRlp
