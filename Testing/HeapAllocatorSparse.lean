module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparse

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent entry indices, including the originally aliased errno helper. -/
example : heapAllocatorIndex 0 = some 42 ∧ heapAllocatorIndex 3 = some 43 ∧
    heapAllocatorIndex 4 = some 44 ∧ heapAllocatorIndex 9 = some 49 ∧
    heapAllocatorIndex 13 = some 52 ∧ heapAllocatorIndex 20 = some 41 := by decide
example : heapAllocatorIndex 2 = none ∧ heapAllocatorIndex 10 = none ∧
    heapAllocatorIndex 21 = none ∧ heapAllocatorIndex 24 = none := by decide
example : (List.range 24).filterMap heapAllocatorIndex =
    [42, 56, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58,
      59, 41, 61, 62] := by decide
example : ((List.range 24).filterMap heapAllocatorIndex).Nodup := by decide

example : heapAllocatorSymbolCheck "__errno_location" = true ∧
    heapAllocatorSymbolCheck "___errno_location" = true := by decide
example : heapAllocatorSymbolCheck "default_malloc" = true ∧
    heapAllocatorSymbolCheck "alloc_slot" = true ∧
    heapAllocatorSymbolCheck "nontrivial_free" = true := by decide
example : heapAllocatorSymbolCheck "debruijn32.4681" = true ∧
    heapAllocatorSymbolCheck "debruijn32.5048" = true ∧
    heapAllocatorSymbolCheck "__malloc_context" = true ∧
    heapAllocatorSymbolCheck "__libc" = true := by decide
/- The absent blocks and the noninjective renaming cannot pass as code matches. -/
example : heapAllocatorSymbolCheck "calloc" = false ∧
    heapAllocatorSymbolCheck "__malloc_allzerop" = false ∧
    heapAllocatorSymbolCheck "memset" = false := by decide
example : heapAllocatorSymbolCheck "default_malloc [musl_heap]" = false ∧
    heapAllocatorSymbolCheck "alloc_slot [musl_heap]" = false := by decide

example (mpl : MultiPlacement) :
    (heapAllocatorSparsePlacement mpl).base 0 = mpl.base 42 ∧
    (heapAllocatorSparsePlacement mpl).base 4 = mpl.base 44 ∧
    (heapAllocatorSparsePlacement mpl).base 20 = mpl.base 41 := by
  exact ⟨heapAllocator_sparse_base mpl 0 42 (by decide),
    heapAllocator_sparse_base mpl 4 44 (by decide),
    heapAllocator_sparse_base mpl 20 41 (by decide)⟩
example (mpl : MultiPlacement) (off : Nat) :
    (heapAllocatorSparsePlacement mpl).relax 4 off = mpl.relax 44 off ∧
    (heapAllocatorSparsePlacement mpl).b2b 4 off = mpl.b2b 44 off := ⟨rfl, rfl⟩
example (mpl : MultiPlacement) :
    mallocngLib.resolve (heapAllocatorSparsePlacement mpl) "___errno_location" =
      mpl.base 42 := by
  simpa only [show heapAllocatorSym "___errno_location" = "__errno_location" by decide,
    MultiPlacedLib.resolve, show lookupBlockSym "__errno_location"
    alloyRlpHeapMultiLib.blocks = some (42, 0) by decide, BitVec.add_zero] using
    heapAllocator_sparse_resolve mpl "___errno_location" (by decide)
example (mpl : MultiPlacement) :
    mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl) =
      { heapMallocngAddrs mpl with base := mpl.base 42 } :=
  heapAllocator_sparse_addrs mpl
example (mpl : MultiPlacement) (tp : BitVec 64) :
    MallocngRuntime (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp =
      MallocngRuntime (heapMallocngAddrs mpl) tp :=
  heapAllocator_sparse_runtime mpl tp
example (mpl : MultiPlacement) :
    MallocngRoTablesAt (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) =
      MallocngRoTablesAt (heapMallocngAddrs mpl) :=
  heapAllocator_sparse_roTables mpl

/- No full stock loading hypothesis, concrete address layout, or successful
allocation hypothesis is present in these real-entry-point checks. -/
example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4).CodeLoaded m :=
  heapAllocator_sparse_codeLoaded hh 4 (by decide)
example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 20).CodeLoaded m :=
  heapAllocator_sparse_codeLoaded hh 20 (by decide)
example {mpl : MultiPlacement} {P : Program} {s0 sf : State}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem) (he : Steps P s0 sf) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 14).CodeLoaded sf.mem :=
  heapAllocator_sparse_codeLoaded_after hh he 14 (by decide)
example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) (pc : BitVec 64) (inst : Instr)
    (hf : (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).fetch pc =
      some inst) :
    (alloyRlpHeapMultiLib.blockProgram mpl 12).fetchMem m pc = some inst :=
  heapAllocator_sparse_fetchMem hh i hi 12 pc inst hf
example {mpl : MultiPlacement} {s : State}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl s.mem) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) {target : BitVec 64} {pre : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : SepWP (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i)
      target s pre post oom) :
    SepWP (alloyRlpHeapMultiLib.blockProgram mpl 12) target s pre post oom :=
  heapAllocator_sparse_sepWP hh i hi 12 h
example : heapAllocatorEntryBranchesCheck = true :=
  heapAllocator_sparse_entry_branches
example {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    ∃ j ∈ heapAllocatorStockIndices,
      (mallocngLib.blockLib 4).text.target
          (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) 4)
          { off := 0, kind := .jump26, sym := "__libc_malloc_impl" } =
        (heapAllocatorSparsePlacement mpl).base j ∧
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) j).CodeLoaded m :=
  heapAllocator_sparse_branch_target hh 4 (by decide) _ (by decide) (by decide)

end CaseStudies.AlloyRlp.Testing
