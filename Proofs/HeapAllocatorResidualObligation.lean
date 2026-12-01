module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FreeToLibc
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBridgeClosed
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The residual allocator obligation, stated exactly

Existing partial `decode_vec_u8` proofs provide caller-side paths, cleanup cutpoints, the three
trampolines to allocator entries, the absence of discarded stock blocks from the reachable set,
and exact-state trampoline transports. The full repeated-growth composition is still open.

The allocator part is one explicit obligation: the real `malloc`, `realloc` and `free` entry contracts
*over the extracted block set*, not over stock `mallocngLib`. `HeapAllocatorBridgeClosed` shows why
the stock contracts cannot be reused, and `HeapAllocatorEntryClosure` shows which blocks a
replacement would have to cover.

`HeapAllocatorTransport` now names that obligation with three distinct, upstream-shaped
specifications and proves `heapExtractedAllocatorContract_of_allocatorContract`: the single named
`hAlloc : AllocatorContract J mpl` premise supplies it by proved loading discharge and
byte-identical transport. This module
retains the entry/closure/loading checks; no public `DecodeVecU8Correct` target is changed.

`HeapAllocatorTransport` shows why upstream `withCL` statements cannot supply it directly
(their whole-stock-library `CodeLoaded` is unsatisfiable at this extraction). The explicit
`AllocatorContract` instead states the three stock sparse entries with restricted stock loading.
`heapStockLoaded_of_extracted` discharges that loading inside the transport, which supplies
extracted blocks `44`/`52`/`43` without any further hypothesis. No derivation from upstream
`entries_ok` or full consistency model is claimed. -/

/-- The three real allocator entries the decoder calls, as extracted block indices: `malloc`,
`realloc` and `free` (in the order the decoder reaches them). -/
def heapAllocatorEntries : List Nat := [44, 52, 43]

theorem heapAllocatorEntries_shape :
    heapAllocatorEntries = [44, 52, 43] ∧ heapAllocatorEntries.length = 3 :=
  ⟨rfl, by decide⟩

/-- The blocks a replacement entry contract would have to cover: the union of the three entry
closures, all of which are paired blocks. -/
theorem heapAllocatorEntries_covered :
    (heapEntryClosure heapAllocatorEntries).all
      (fun i => heapPairedBlocks.contains i) = true := by
  decide

/-- The entry closures as block counts, which is what a replacement transport must span. -/
theorem heapAllocatorEntries_closure_sizes :
    (heapEntryClosure [44]).length = 13 ∧
      (heapEntryClosure [52]).length = 17 ∧
      (heapEntryClosure [43]).length = 9 ∧
      (heapEntryClosure heapAllocatorEntries).length = 19 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/- `heapExtractedAllocatorContract` is defined in HeapAllocatorTransport with the actual three
upstream specifications, replacing the former common-Spec-Unit placeholder. -/

/-- The obligation's loading side needs nothing beyond the library's own `CodeLoaded`: the three
entry blocks are loaded exactly when the library is. This is the one part of the obligation that is
already available, and it is why a replacement contract only has to prove behaviour, not loading. -/
theorem heapAllocatorEntries_loaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (alloyRlpHeapMultiLib.blockProgram mpl 44).CodeLoaded m ∧
      (alloyRlpHeapMultiLib.blockProgram mpl 52).CodeLoaded m ∧
      (alloyRlpHeapMultiLib.blockProgram mpl 43).CodeLoaded m :=
  ⟨hh 44 (by decide), hh 52 (by decide), hh 43 (by decide)⟩

/-- Restatement of `heapExtractedAllocatorContract_of_sparse` at this module's own entry list:
supplying the three stock sparse-block statements for every placement yields the extracted
`44`/`52`/`43` contracts at their own extracted bases. This is the current best reduction of the
obligation above; it neither assumes the obligation nor hides it behind an extra premise. -/
theorem heapAllocatorEntries_of_sparse_entries {spec : MultiPlacement → Spec Unit}
    (h4 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
        ((heapAllocatorSparsePlacement mpl).base 4) (spec mpl))
    (h13 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
        ((heapAllocatorSparsePlacement mpl).base 13) (spec mpl))
    (h3 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
        ((heapAllocatorSparsePlacement mpl).base 3) (spec mpl)) :
    ∀ mpl : MultiPlacement,
      (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) (mpl.base 44) (spec mpl)) ∧
        (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 52) (mpl.base 52) (spec mpl)) ∧
        (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 43) (mpl.base 43) (spec mpl)) :=
  heapExtractedAllocatorContract_of_sparse h4 h13 h3

end CaseStudies.AlloyRlp.Proofs
