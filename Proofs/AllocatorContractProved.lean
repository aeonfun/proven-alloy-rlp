module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryRealloc
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryRealloc
public import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
import all CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import all CaseStudies.AlloyRlp.Proofs.AllocatorInterface

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs AllocatorEntry

/-- All three reviewed entry clauses follow from validity of the carried table. -/
theorem allocatorContract_of_carried_placeable {mpl : MultiPlacement}
    (hp : heapAllocatorCarried.Placeable (heapAllocatorSparsePlacement mpl)) :
    AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface mpl := by
  letI : HeapAllocatorCarriedPlacement :=
    { mpl := heapAllocatorSparsePlacement mpl
      svc := Syscall.standard
      placeable := hp
      svcValid := mallocngSvcValid_standard }
  exact {
    malloc_ok := fun γ => stockEntry_of_carried_placeable hp (by decide)
      (Malloc.carried_malloc_entry_ok γ)
    realloc_ok := fun γ => stockEntry_of_carried_placeable hp (by decide)
      (Realloc.carried_realloc_entry_ok allocatorReallocMallocHyp_proved γ)
    free_ok := allocatorFree_ok_of_carried_placeable hp
  }

/-- Heap validity supplies the carried allocator geometry. -/
theorem allocatorContract_of_placeable (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    AllocatorContract CaseStudies.AlloyRlp.mallocngIface mpl := by
  simpa only [allocatorInterface_upstream] using
    allocatorContract_of_carried_placeable (heapAllocatorCarried_placeable hp)

/-- Tier C validity supplies the append view; exact stock agreement gives the raw view. -/
theorem allocatorContract_of_tierC_placeable (mpl : MultiPlacement)
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    AllocatorContract CaseStudies.AlloyRlp.mallocngIface
      (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl) := by
  have h := allocatorContract_of_carried_placeable (appendAllocator_carried_placeable hp)
  have hr := allocatorContract_of_stock_agreement
    (raw_append_stock_base mpl) (raw_append_stock_code mpl)
    ((appendAllocator_sparse_addrs mpl).trans (Raw.raw_allocator_addrs mpl).symm) h
  simpa only [allocatorInterface_upstream, Raw.raw_allocator_heap_placement_spec] using hr

end CaseStudies.AlloyRlp.Proofs
