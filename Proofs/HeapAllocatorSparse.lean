module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCode
public import ProofLib.Placed.Multi

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000

def heapAllocatorSymbolCheck (s : String) : Bool :=
  match lookupBlockSym s mallocngLib.blocks,
      lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks with
  | none, none => true
  | some (i, off), some (k, off') =>
      decide (heapAllocatorIndex i = some k ∧ off = off')
  | _, _ => false

theorem heapAllocator_sparse_certificates :
    heapAllocatorBlocks.all (fun p =>
      decide (heapAllocatorIndex p.1 = some p.2) &&
      (mallocngLib.blockLib p.1).text.relocs.all
        (fun r => heapAllocatorSymbolCheck r.sym)) = true := by
  decide

/-- Coherent resolution of both code and data symbols, at arbitrary addresses.
The checker does not assume global injectivity of the renaming function. -/
theorem heapAllocator_sparse_resolve (mpl : MultiPlacement) (s : String)
    (hc : heapAllocatorSymbolCheck s = true) :
    mallocngLib.resolve (heapAllocatorSparsePlacement mpl) s =
      alloyRlpHeapMultiLib.resolve mpl (heapAllocatorSym s) := by
  unfold heapAllocatorSymbolCheck at hc
  unfold MultiPlacedLib.resolve
  cases hs : lookupBlockSym s mallocngLib.blocks with
  | none =>
    cases hd : lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks with
    | none => simp only [heapAllocatorSparsePlacement, MultiPlacedLib.resolve, hd]
    | some p => simp [hs, hd] at hc
  | some p =>
    rcases p with ⟨i, off⟩
    cases hd : lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks with
    | none => simp [hs, hd] at hc
    | some p =>
      rcases p with ⟨k, off'⟩
      have he : heapAllocatorIndex i = some k ∧ off = off' := by
        simpa only [hs, hd, decide_eq_true_eq] using hc
      simp only [heapAllocatorSparsePlacement, he.1, Option.getD_some, he.2]

/-- With no block-local relocation targets or weak branches, patched bytes
depend on the symbol map only at actual relocation symbols. B2B/weak flags
are not silently fixed; they simply have no candidates in these blocks. -/
theorem heapAllocator_patched_congr {blk : CodeBlock} {pl ql : Placement}
    (hb : pl.base = ql.base) (hr : pl.relax = ql.relax)
    (hw : blk.weakRefs = [])
    (hn : ∀ r ∈ blk.relocs, lookup r.sym blk.symbols = none)
    (hρ : ∀ r ∈ blk.relocs, pl.ρ r.sym = ql.ρ r.sym) :
    blk.patched pl = blk.patched ql := by
  unfold CodeBlock.patched
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j _
  apply congrArg bytesOfWordLE
  cases hc : blk.relocAt? (4 * j) with
  | none => simp only [CodeBlock.patchedWord, hc]
  | some r =>
    have hm := CodeBlock.relocAt?_mem hc
    have ht : blk.target pl r = blk.target ql r := by
      simp only [CodeBlock.target, CodeBlock.resolve, hn r hm, hρ r hm]
    have hnext : blk.b2bNext? r = none := by
      simp [CodeBlock.b2bNext?, hn r hm]
    simp only [CodeBlock.patchedWord, hc, CodeBlock.relaxedAt, hb, hr, ht,
      CodeBlock.undefWeakBranch, hw, List.contains_nil, Bool.false_and,
      CodeBlock.relocTarget, hnext, ite_self]

/-- All twenty exact-length blocks now use the same stock MultiPlacement,
rather than independent block-local symbol maps. -/
theorem heapAllocator_sparse_patched (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).code =
      (alloyRlpHeapMultiLib.blockProgram mpl k).code := by
  have hc := List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hi := hs.1
  have ht := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ht
  change (mallocngLib.blockLib i).text.patched
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) =
    (alloyRlpHeapMultiLib.blockLib k).text.patched
      (alloyRlpHeapMultiLib.blockPlacement mpl k)
  rw [← heapAllocator_blocks_patched i k hik]
  apply heapAllocator_patched_congr
  · simp only [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement,
      heapAllocatorTextPlacement, hi, Option.getD_some]
  · simp only [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement,
      heapAllocatorTextPlacement, hi, Option.getD_some]
  · exact ht.1.1.1.1.2
  · exact ht.1.1.2
  · intro r hm
    have hd : heapAllocatorReloc r ∈ (alloyRlpHeapMultiLib.blockLib k).text.relocs := by
      rw [← ht.1.1.1.1.1.2]
      exact List.mem_map.mpr ⟨r, hm, rfl⟩
    have hn := ht.1.2 (heapAllocatorReloc r) hd
    change mallocngLib.resolve (heapAllocatorSparsePlacement mpl) r.sym =
      (alloyRlpHeapMultiLib.blockLib k).text.resolve
        (alloyRlpHeapMultiLib.blockPlacement mpl k) (heapAllocatorSym r.sym)
    rw [CodeBlock.resolve, show lookup (heapAllocatorSym r.sym)
      (alloyRlpHeapMultiLib.blockLib k).text.symbols = none from hn]
    exact heapAllocator_sparse_resolve mpl r.sym (hs.2 r hm)

theorem heapAllocator_sparse_base (mpl : MultiPlacement) (i k : Nat)
    (hi : heapAllocatorIndex i = some k) :
    (heapAllocatorSparsePlacement mpl).base i = mpl.base k := by
  simp only [heapAllocatorSparsePlacement, hi, Option.getD_some]

/-- Same-memory loaded code under that single global stock view. The absent
calloc/allzerop/memset premises of the public entries theorem are not asserted. -/
theorem heapAllocator_sparse_codeLoaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    ∀ i ∈ heapAllocatorStockIndices,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m := by
  intro i hi
  rcases List.mem_append.mp hi with hm | hm
  · obtain ⟨⟨j, k⟩, hjk, he⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    have hb := List.all_eq_true.mp heapAllocator_block_bounds (i, k) hjk
    have hki := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hjk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hki
    exact (hh k (of_decide_eq_true hb).2).of_base_code
      (heapAllocator_sparse_base mpl i k hki.1) (heapAllocator_sparse_patched mpl i k hjk)
  · have he : i = 20 := by simpa only [List.mem_singleton] using hm
    subst i
    apply heapAllocator_codeLoaded_prefix (hh 41 (by decide))
      (heapAllocator_sparse_base mpl 20 41 (by decide)) 396
    exact heapAllocator_memcpy_prefix _ _

/-- The global view changes exactly the nominal base. Every actual static-data
address, including the renamed local tables, is the reviewed address. This
does not assert base-insensitivity of an arbitrary allocator interface. -/
theorem heapAllocator_sparse_addrs (mpl : MultiPlacement) :
    mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl) =
      { heapMallocngAddrs mpl with base := mpl.base 42 } := by
  rfl

theorem heapAllocator_sparse_runtime (mpl : MultiPlacement) (tp : BitVec 64) :
    MallocngRuntime (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp =
      MallocngRuntime (heapMallocngAddrs mpl) tp := by
  rw [heapAllocator_sparse_addrs]
  rfl

theorem heapAllocator_sparse_roTables (mpl : MultiPlacement) :
    MallocngRoTablesAt (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) =
      MallocngRoTablesAt (heapMallocngAddrs mpl) := by
  rw [heapAllocator_sparse_addrs]
  rfl

/-- Every retained stock instruction fetch is an actual fetch in the original
RLP-loaded memory. The active block need not be the allocator block: execution
uses memory, not a replacement program image. -/
theorem heapAllocator_sparse_fetchMem {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) (j : Nat) (pc : BitVec 64) (inst : Instr)
    (hf : (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).fetch pc =
      some inst) :
    (alloyRlpHeapMultiLib.blockProgram mpl j).fetchMem m pc = some inst := by
  have h := Program.fetchMem_of_fetch (heapAllocator_sparse_codeLoaded hh i hi) hf
  simpa only [Program.fetchMem, MultiPlacedLib.externAt?_blockProgram_none] using h

/-- Sparse loading is retained after any real execution, including an OOM
endpoint. There is no assumption that the execution remains in the allocator. -/
theorem heapAllocator_sparse_codeLoaded_after {mpl : MultiPlacement} {P : Program}
    {s0 sf : State} (hh : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem)
    (he : Steps P s0 sf) :
    ∀ i ∈ heapAllocatorStockIndices,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded sf.mem :=
  fun i hi => (heapAllocator_sparse_codeLoaded hh i hi).of_keepsFrozen he.keepsFrozen

/-- Use a sparse stock-block WP in the real RLP program. The premise is that
block's WP, not a public full-library contract with an unsatisfied CodeLoaded
precondition. No ghost ownership or allocator success is manufactured here. -/
theorem heapAllocator_sparse_sepWP {mpl : MultiPlacement} {s : State}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl s.mem) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) (j : Nat)
    {target : BitVec 64} {pre : SepProp} {post : State → SepProp → Prop}
    {oom : State → SepProp}
    (h : SepWP (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i)
      target s pre post oom) :
    SepWP (alloyRlpHeapMultiLib.blockProgram mpl j) target s pre post oom := by
  apply SepWP.of_sameHooks (P := alloyRlpHeapMultiLib.blockProgram mpl j)
    (Q := mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) (fun pc => ?_) rfl
    (heapAllocator_sparse_codeLoaded hh i hi) h
  simp only [MultiPlacedLib.externAt?_blockProgram_none]

/-- Strengthen graph closure to actual entry targets: no nonzero addend,
interior label, block-local B2B candidate, or discarded target is hidden by
the coarser direct-branch graph check. -/
def heapAllocatorEntryBranchesCheck : Bool :=
  heapAllocatorStockIndices.all fun i =>
    (mallocngLib.blockLib i).text.relocs.all fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        decide (lookup r.sym (mallocngLib.blockLib i).text.symbols = none) &&
        decide (r.addend = 0) &&
        match lookupBlockSym r.sym mallocngLib.blocks with
        | some (j, off) => decide (off = 0) && heapAllocatorStockIndices.contains j
        | none => false
      else true

theorem heapAllocator_sparse_entry_branches :
    heapAllocatorEntryBranchesCheck = true := by decide

/-- Every direct call/jump relocation from retained stock code targets the
entry of another actually loaded retained block in this same memory. This
is static target soundness, not closure of returns or whole executions. -/
theorem heapAllocator_sparse_branch_target {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) (r : RelocEntry)
    (hr : r ∈ (mallocngLib.blockLib i).text.relocs)
    (hb : (r.kind == .call26 || r.kind == .jump26) = true) :
    ∃ j ∈ heapAllocatorStockIndices,
      (mallocngLib.blockLib i).text.target
          (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) r =
        (heapAllocatorSparsePlacement mpl).base j ∧
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) j).CodeLoaded m := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp heapAllocator_sparse_entry_branches i hi) r hr
  simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hn, ha⟩, ht⟩
  cases hl : lookupBlockSym r.sym mallocngLib.blocks with
  | none => simp [hl] at ht
  | some p =>
    rcases p with ⟨j, off⟩
    simp only [hl, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at ht
    refine ⟨j, ht.2, ?_, heapAllocator_sparse_codeLoaded hh j ht.2⟩
    simp only [CodeBlock.target, CodeBlock.resolve, hn, MultiPlacedLib.blockPlacement,
      MultiPlacedLib.resolve, hl, ht.1, ha, addSignedAddr, BitVec.add_zero]
    rfl

end CaseStudies.AlloyRlp.Proofs
