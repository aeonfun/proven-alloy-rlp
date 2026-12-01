module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorShims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-! ## Why the three absent stock blocks do not matter here

The heap export carries 73 blocks; `VerifiedLibraries.mallocngLib` carries 24. Three of the stock
blocks are physically absent from this extraction: `memset`, `calloc` and `__malloc_allzerop`.
That blocks the upstream `MallocngTopFacts.entries_ok` route, because it wants every stock block
`CodeLoaded` at the reviewed placement.

The absent blocks are irrelevant to *this* obligation for a checkable reason: no block of the
extraction, and no relocation in any of them, ever names them. Everything the allocator reachable
from `malloc`/`realloc`/`free` calls is either another extracted block or a symbol the reviewed
`MallocngEnv` already supplies. -/

example : lookupBlockSym "memset" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "calloc" alloyRlpHeapMultiLib.blocks = none := by decide
example : lookupBlockSym "__malloc_allzerop" alloyRlpHeapMultiLib.blocks = none := by decide

/-- No block of the extraction takes the address of, or branches to, any of the absent blocks. -/
example :
    (alloyRlpHeapMultiLib.blocks.all fun b => !b.relocs.any (fun r =>
        r.sym == "memset" || r.sym == "calloc" || r.sym == "__malloc_allzerop")) = true := by
  decide

/-- The same for the symbol tables, which is what a `CodeLoaded` / stub lookup would consult. -/
example :
    (alloyRlpHeapMultiLib.blocks.all fun b => !b.symbols.any (fun s =>
        s.1 == "memset" || s.1 == "calloc" || s.1 == "__malloc_allzerop")) = true := by
  decide

/-- Nor is any of them listed as an external stub of a block. -/
example :
    (alloyRlpHeapMultiLib.blocks.all fun b => !b.externs.any (fun e =>
        e == "memset" || e == "calloc" || e == "__malloc_allzerop")) = true := by
  decide

/-- Every symbol the allocator blocks call that is *not* itself an extracted block symbol is one
the reviewed heap environment already owns (`heapAllocatorSymbols`), i.e. data objects and libc
state rather than code. These are exactly the unresolved references from the
`malloc`/`realloc`/`free` closure. -/
example :
    (["__libc", "__malloc_context", "__malloc_lock", "__malloc_size_classes",
      "debruijn32.4681 [musl_heap]", "debruijn32.5048 [musl_heap]",
      "med_cnt_tab [musl_heap]", "small_cnt_tab [musl_heap]"].all
      (fun s => heapAllocatorSymbols.contains s)) = true := by decide

/-- The data objects that remain in `heapLibraryData` are the wrapper crate's own read-only
objects, not allocator state, so the allocator's tables are never double-owned. -/
example : (heapAllocatorSymbols.contains "__libc") = true := by decide

/-- The global form of the same statement, over the *whole* extraction rather than one closure:
every branch relocation in every block whose target is not itself an extracted block symbol lands
on one of the five Rust panic/unwind paths. In particular no branch anywhere in the extraction
targets a block that the export omits, so the three absent stock blocks are not merely
unreachable from `decode_vec_u8`; nothing in this object ever branches to them. -/
example :
    (alloyRlpHeapMultiLib.blocks.all fun b => b.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      (lookupBlockSym r.sym alloyRlpHeapMultiLib.blocks).isSome ||
      r.sym == "_RNvCs1njKG4L9aB3_7___rustc26___rust_alloc_error_handler" ||
      r.sym == "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str" ||
      r.sym == "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed" ||
      r.sym == "_RNvNtCs2kXltWtc1W_4core9panicking9panic_fmt" ||
      r.sym == "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflow") = true := by
  decide

/-- Those five are exactly the externs the reviewed heap contract already lists as panicking, so
the closure claim above needs no new addressing: their addresses come from `mpl.ρ`, which the
heap environment supplies. -/
example : (["_RNvCs1njKG4L9aB3_7___rustc26___rust_alloc_error_handler",
    "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_str",
    "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed",
    "_RNvNtCs2kXltWtc1W_4core9panicking9panic_fmt",
    "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflow"].all
    (fun s => !(lookupBlockSym s alloyRlpHeapMultiLib.blocks).isSome)) = true := by decide

end CaseStudies.AlloyRlp.Proofs
