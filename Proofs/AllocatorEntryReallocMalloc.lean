module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMalloc
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMalloc
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocContracts
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocContracts

@[expose] public section

set_option maxHeartbeats 2000000

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

/-- The carried malloc proof supplies exactly the tight-K contract used by realloc. -/
theorem allocatorReallocMallocHyp_proved [HeapAllocatorCarriedPlacement] :
    Realloc.AllocatorReallocMallocHyp cmpl := by
  intro γ tp brkStart b ivs0 req
  exact Malloc.placed_libcMallocImpl_tightK_uncond_ok Malloc.placed_allocMeta_full_ok
    (Malloc.placed_allocSlot_full_ok Malloc.placed_allocMeta_full_ok)
    γ tp brkStart b ivs0 req

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
