module

public import CaseStudies.AlloyRlp.Proofs.AllocatorContractProved
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocImpl
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocInternalPlaced
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced
import all CaseStudies.AlloyRlp.Proofs.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs AllocatorEntry

/-! Concrete tight allocator entries for Tier B. These retain the bounds
proved before conversion to AllocatorContract, including realloc's original
request in its terminal OOM clause. Valid placement is the only premise.
The reviewed allocator bundle and every public export remain unchanged. -/

/-- The carried malloc proof at the actual extracted entry, with tight
normal accounting and terminal OOM. Restricted loading is discharged from
the extracted image, as for the existing loose entry. -/
theorem heapAllocator_malloc_tight_of_placeable {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (ToBaseSpec.toSpec (mallocngMallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))) (mpl.base 44))) := by
  letI : HeapAllocatorCarriedPlacement :=
    { mpl := heapAllocatorSparsePlacement mpl
      svc := Syscall.standard
      placeable := heapAllocatorCarried_placeable hp
      svcValid := mallocngSvcValid_standard }
  have hstock := stockEntry_of_carried hp (by decide : 4 ∈ heapAllocatorStockIndices)
    (Malloc.carried_malloc_tight_ok γ)
  have hextracted := heapAllocator_sparse_subroutine_ok 4 44 (by decide)
    (withStockCL_of_extracted hstock)
  change subroutine_ok _ ((heapAllocatorSparsePlacement mpl).base 4)
    (alloyRlpHeapMultiLib.withCodeLoaded mpl
      (ToBaseSpec.toSpec (mallocngMallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
        ((heapAllocatorSparsePlacement mpl).base 4))) at hextracted
  simpa only [heapAllocator_sparse_base mpl 4 44 (by decide)] using hextracted

/-- Realloc's tight terminal bound is proved for the real entry and the
same generic initialized-block ownership as its reviewed contract. In
particular it needs no extra alignment token or allocator hypothesis. -/
theorem heapAllocator_realloc_tight_of_placeable {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 52) (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (ToBaseSpec.toSpec (mallocngReallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))) (mpl.base 52))) := by
  letI : HeapAllocatorCarriedPlacement :=
    { mpl := heapAllocatorSparsePlacement mpl
      svc := Syscall.standard
      placeable := heapAllocatorCarried_placeable hp
      svcValid := mallocngSvcValid_standard }
  have hfree : LibcFreePlaced272Stmt :=
    placed_libcFree_272_ok carried_nontrivialFree_ok
  have hstock := stockEntry_of_carried hp (by decide : 13 ∈ heapAllocatorStockIndices)
    (Realloc.reallocPlaced_entry_tight_ok allocatorReallocMallocHyp_proved hfree γ)
  have hextracted := heapAllocator_sparse_subroutine_ok 13 52 (by decide)
    (withStockCL_of_extracted hstock)
  change subroutine_ok _ ((heapAllocatorSparsePlacement mpl).base 13)
    (alloyRlpHeapMultiLib.withCodeLoaded mpl
      (ToBaseSpec.toSpec (mallocngReallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
        ((heapAllocatorSparsePlacement mpl).base 13))) at hextracted
  simpa only [heapAllocator_sparse_base mpl 13 52 (by decide)] using hextracted

/-- Tight malloc in any actual hook-free caller using the standard handler. -/
theorem heapAllocator_malloc_tight_cross {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngMallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 44))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 44) (by decide)
    (heapAllocator_malloc_tight_of_placeable hp γ) hno hsvc

/-- Tight realloc in the caller's unchanged program. Its normal mapped-delta
allowance remains the upstream loose allowance; only OOM uses the original
request. This distinction matters when composing successful calls. -/
theorem heapAllocator_realloc_tight_cross {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngReallocTightSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 52))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 52) (by decide)
    (heapAllocator_realloc_tight_of_placeable hp γ) hno hsvc

end CaseStudies.AlloyRlp.Proofs
