module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMalloc
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMalloc

@[expose] public section

set_option maxHeartbeats 2000000

/-! Reproducible kernel dependency check for the complete valid-placement malloc entry. -/
#print axioms CaseStudies.AlloyRlp.Proofs.AllocatorEntry.allocatorMalloc_ok_of_placeable
