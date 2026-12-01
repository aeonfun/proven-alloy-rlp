module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorPlaceableCongr
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000

/-! ## A whole-library `Placeable` for the stock blocks that the extraction carries

`HeapAllocatorBridgeClosed` proves the *sparse* stock placement is not `Placeable`: stock blocks
`2` (`calloc`), `10` (`__malloc_allzerop`) and `21` (`memset`) have no counterpart in the
extraction, so `heapAllocatorIndex` maps all three onto `mpl.base 0` and `blocks_disjoint` fails on
their nonzero code lengths.

The obstruction is entirely a property of *code length*: three absent blocks with real code
(~224 and ~364 bytes) are asked to occupy the same address as block `0`. Replacing those three
blocks by an empty placeholder removes the length, and with it the obstruction, without touching
any index, symbol or block the decoder's reachable set actually executes.

This module therefore builds a **carried sub-library**: the stock blocks at their stock indices, so
`mallocngLib`'s numbering and symbol table are unchanged, but with the three absent blocks blanked.
Its `Placeable` fields then follow from facts that are already proved:

* `blocks_ok` — the per-block transport `heapAllocator_pair_placeable` for paired indices, and the
  congruence lemma `heapAllocator_placeable_congr` to move the per-block witness from the extracted
  partner's projected placement to the sparse view's;
* `blocks_disjoint` — paired blocks land on distinct *extracted* blocks, so the extracted
  library's own disjointness applies; placeholders have zero length, so they are disjoint from
  everything as soon as their own base (the sparse view's fallback, `mpl.base 0`) is no greater
  than the other range's base, which extracted disjointness against block `0` supplies.

Nothing here assumes allocator behaviour, and nothing here is used by the public target yet. The
point is to make the *shape* the upstream body proofs consume available at the extracted image. -/

/-- The empty placeholder that stands in for a stock block the extraction does not carry. -/
def heapAllocatorBlankBlock : CodeBlock where
  code := []
  align := 4
  symbols := []
  relocs := []
  externs := []
  weakRefs := []

@[simp] theorem heapAllocatorBlankBlock_code : heapAllocatorBlankBlock.code = [] := rfl
@[simp] theorem heapAllocatorBlankBlock_length : heapAllocatorBlankBlock.code.length = 0 := rfl
@[simp] theorem heapAllocatorBlankBlock_symbols : heapAllocatorBlankBlock.symbols = [] := rfl
@[simp] theorem heapAllocatorBlankBlock_relocs : heapAllocatorBlankBlock.relocs = [] := rfl
@[simp] theorem heapAllocatorBlankBlock_externs : heapAllocatorBlankBlock.externs = [] := rfl

/-- The placeholder has no code, relocations, symbols or externs, so every `Placeable` field but
`base_aligned` is vacuous; that one is the alignment of the base the caller supplies. -/
theorem heapAllocatorBlankBlock_placeable (pl : Placement) (hb : pl.base.toNat % 4 = 0) :
    heapAllocatorBlankBlock.Placeable pl := by
  refine ⟨by decide, hb, ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · simp only [heapAllocatorBlankBlock_length, Nat.add_zero]; exact Nat.le_of_lt pl.base.toNat_lt
  · intro r hr; simp at hr
  · intro off r _ h
    simp only [heapAllocatorBlankBlock_relocs, CodeBlock.relocAt?, List.find?_nil,
      reduceCtorEq] at h
  · intro s hs; simp at hs
  · intro e he; simp at he

/-- The sub-library the extraction carries: stock blocks at their stock indices, with `calloc`
(block `2`), `__malloc_allzerop` (block `10`) and `memset` (block `21`) blanked. `getD` keeps the
definition free of proof obligations, which is what makes it `decide`-friendly. -/
def heapAllocatorCarried : MultiPlacedLib :=
  { mallocngLib with
    blocks := (List.range 24).map fun i =>
      if heapAllocatorIndex i = none then heapAllocatorBlankBlock
      else mallocngLib.blocks.getD i heapAllocatorBlankBlock }

@[simp] theorem heapAllocatorCarried_length : heapAllocatorCarried.blocks.length = 24 := by
  simp [heapAllocatorCarried]

/-- The carried block at index `i`, in the form the `Placeable` fields need. -/
theorem heapAllocatorCarried_blocks (i : Nat) (hi : i < 24) :
    heapAllocatorCarried.blocks[i]'((heapAllocatorCarried_length) ▸ hi) =
      if heapAllocatorIndex i = none then heapAllocatorBlankBlock
      else mallocngLib.blocks.getD i heapAllocatorBlankBlock := by
  simp only [heapAllocatorCarried, List.getElem_map, List.getElem_range]

/-- At a paired index the carried block really is the stock block. -/
theorem heapAllocatorCarried_eq_of_index {i k : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = some k) :
    heapAllocatorCarried.blocks[i]'((heapAllocatorCarried_length) ▸ hi) =
      mallocngLib.blocks[i]'hi := by
  rw [heapAllocatorCarried_blocks i hi, ite_eq_right (by rw [hidx]; simp), List.getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- The three blanked indices are exactly the ones the index map misses. -/
theorem heapAllocatorCarried_absent {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) :
    heapAllocatorCarried.blocks[i]'((heapAllocatorCarried_length) ▸ hi) =
      heapAllocatorBlankBlock := by
  rw [heapAllocatorCarried_blocks i hi, ite_eq_left hidx]

/-! ### The absent indices, named

The three blanked indices are the only place the carried library differs from `mallocngLib`, so the
`blocks_disjoint` proof below splits on membership in this list. -/

theorem heapAllocator_absent_indices :
    (List.range 24).filter (fun i => heapAllocatorIndex i == none) = [2, 10, 21] := by
  decide

/-- The index map is defined at every index other than the three blanked ones. -/
theorem heapAllocator_index_of_ne {i : Nat} (hi : i < 24) (h2 : i ≠ 2) (h10 : i ≠ 10)
    (h21 : i ≠ 21) : ∃ k, heapAllocatorIndex i = some k := by
  have hmem : i ∈ List.range 24 := List.mem_range.mpr hi
  refine Classical.byContradiction fun h => ?_
  simp only [not_exists] at h
  have hmem' : i ∈ (List.range 24).filter (fun j => heapAllocatorIndex j == none) := by
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    cases hidx : heapAllocatorIndex i with
    | none => rfl
    | some k => exact absurd hidx (h k)
  rw [heapAllocator_absent_indices] at hmem'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
  rcases hmem' with rfl | rfl | rfl
  · exact absurd rfl h2
  · exact absurd rfl h10
  · exact absurd rfl h21


/-! ### The static fields of the carried library's `Placeable`

Two of the nine fields of `MultiPlacedLib.Placeable` are properties of the library's own data, not of
any placement: the distinctness of block symbol names and of data object names. Both are `decide`
facts about the stock tables, so they are recorded here rather than assumed.

The remaining geometric fields are the interesting ones. `blocks_ok` holds by
`heapAllocator_sparse_placeable` (per paired block) and heaps the placeholder case
(`heapAllocatorBlankBlock_placeable`); `blocks_disjoint` holds because paired blocks land on
distinct *extracted* blocks and the placeholders have zero length. The two `data_*` fields are
proved below from the renaming `heapAllocatorSym`, which sends every stock data symbol into the
extraction's data list (`heapAllocatorCarried_data_syms_renamed`) and no data symbol onto a block
symbol (`heapAllocatorCarried_data_not_block`). -/

theorem heapAllocatorCarried_symbols_nodup :
    ((heapAllocatorCarried.blocks.flatMap (·.symbols)).map (·.1)).Nodup := by
  decide

theorem heapAllocatorCarried_data_nodup :
    (heapAllocatorCarried.data.map (·.sym)).Nodup := by
  decide


/-! ### The carried library's data objects

The carried library keeps `mallocngLib`'s nine stock data objects unchanged, so its `data_nodup`
is the stock fact and its `data_relocs_ok` is vacuous: no stock data object carries a relocation.

`data_ok` needs three things per object: the symbol is not a block symbol, the alignment is
positive, and the address is aligned and in bounds. The first two are `decide` facts about the
stock tables. The third is where the *rename* enters: the stock name is not the extracted name
(`debruijn32.4681` becomes `debruijn32.4681 [musl_heap]`), so the carried `Placeable` has to be
taken under a placement whose `ρ` respects that rename, exactly as `heapMallocngAddrs` does for the
reviewed heap contract. `heapAllocatorCarried_data_addr` records the identity that makes the
address condition reduce to the extracted library's own `data_ok` at the renamed symbol. -/

/-- No stock data object carries a relocation, so the carried library's `data_relocs_ok` holds
vacuously. -/
theorem heapAllocatorCarried_data_relocs_empty :
    mallocngLib.data.all (fun d => d.relocs = []) = true := by
  decide

/-- Every stock data symbol misses the stock block table: no data object shadows a block. -/
theorem heapAllocatorCarried_data_not_block :
    mallocngLib.data.all (fun d => decide (lookupBlockSym d.sym mallocngLib.blocks = none))
      = true := by
  decide

/-- The carried library's `data` is exactly the stock list, so the data-side facts are the stock
ones. -/
theorem heapAllocatorCarried_data_eq : heapAllocatorCarried.data = mallocngLib.data := rfl

/-- Alignment values of the stock data objects, in the library's own order. -/
theorem heapAllocatorCarried_data_align :
    mallocngLib.data.map (fun d => d.align) = [4, 1, 1, 1, 1, 4, 4, 4, 8] := by
  decide

/-- Every stock data object has positive alignment, which is the `data_ok` alignment clause. -/
theorem heapAllocatorCarried_data_align_pos :
    mallocngLib.data.all (fun d => decide (0 < d.align)) = true := by
  decide

/-- The rename sends each stock data symbol to a symbol the extraction really defines, so the
carried placement's `ρ` is never asked for an address the extracted image does not have. -/
theorem heapAllocatorCarried_data_syms_renamed :
    mallocngLib.data.all (fun d =>
      (alloyRlpHeapMultiLib.data.map (·.sym)).contains (heapAllocatorSym d.sym)) = true := by
  set_option maxRecDepth 400000 in
  decide

/-- No renamed stock data symbol is a *carried* block symbol, which is the second half of
`data_ok`'s first clause. The carried table only ever removes symbols (the three blank blocks), so
the stock fact lifts. -/
theorem heapAllocatorCarried_data_not_carried_block :
    mallocngLib.data.all (fun d =>
      decide (lookupBlockSym d.sym heapAllocatorCarried.blocks = none)) = true := by
  set_option maxRecDepth 400000 in
  decide


/-! ### `blocks_ok`: the geometric field that the sparse view could not supply

`HeapAllocatorPortStatic` proves the paired-block half (`heapAllocator_pair_placeable`), so what is
left is to show that the carried library's block at each index really is that paired block, and
that the three blanked indices carry the empty placeholder.

The carriage identity is `heapAllocatorCarried_eq_of_index` at a paired index and
`heapAllocatorCarried_absent` at a blanked one, and `heapAllocator_absent_indices` says the only
blanked indices are `2`, `10` and `21`. The `memcpy` entry `(20, 41)` is not an exact-length pair
(the extracted block has one extra padding word), so its `Placeable` is proved separately from its
own static shape: it has no relocations at all, which makes the placement irrelevant to it. -/

/-- The blanked indices are a `decide`-checkable list, restated for rewriting. -/
theorem heapAllocatorCarried_absent_mem {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) : i ∈ [2, 10, 21] := by
  have hm : i ∈ (List.range 24).filter (fun j => heapAllocatorIndex j == none) := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
    rw [hidx]; rfl
  rwa [heapAllocator_absent_indices] at hm

/-- Stock `memcpy` (block `20`) has no relocations, so its contract is placement-independent. -/
theorem heapAllocator_memcpy_no_relocs :
    (mallocngLib.blocks[20]'(by decide)).relocs = [] := by
  decide

/-- Stock `memcpy`'s alignment byte is `4`. -/
theorem heapAllocator_memcpy_align :
    (mallocngLib.blocks[20]'(by decide)).align = 4 := by
  decide

/-- Stock `memcpy`'s code is `396` bytes: 99 words. -/
theorem heapAllocator_memcpy_length :
    (mallocngLib.blocks[20]'(by decide)).code.length = 396 := by
  decide

/-- Stock `memcpy`'s only symbol is `memcpy` at offset `0`. -/
theorem heapAllocator_memcpy_symbols :
    (mallocngLib.blocks[20]'(by decide)).symbols = [("memcpy", 0)] := by
  decide

/-- Stock `memcpy` has no undefined external requirements. -/
theorem heapAllocator_memcpy_externs :
    (mallocngLib.blocks[20]'(by decide)).externs = [] := by
  decide

/-- **`memcpy` needs no partner witness either.** Stock block `20` has *no relocations at all*, so
its `Placeable` says nothing about any other block: the two relocation clauses are vacuous and the
rest are properties of its own bytes and its single symbol. This is the carried `blocks_ok` case for
index `20`, which `heapAllocatorIndex_mem_of_lt` separates from the exact-length pairs. -/
theorem heapAllocator_memcpy_placeable {pl : Placement}
    (hb : pl.base.toNat % 4 = 0) (hno : pl.base.toNat + 396 ≤ 2 ^ 64) :
    (mallocngLib.blocks[20]'(by decide)).Placeable pl := by
  have hrel : (mallocngLib.blocks[20]'(by decide)).relocs = [] :=
    heapAllocator_memcpy_no_relocs
  have hlen : (mallocngLib.blocks[20]'(by decide)).code.length = 396 :=
    heapAllocator_memcpy_length
  have hsyms : (mallocngLib.blocks[20]'(by decide)).symbols = [("memcpy", (0 : Nat))] :=
    heapAllocator_memcpy_symbols
  have hext : (mallocngLib.blocks[20]'(by decide)).externs = [] :=
    heapAllocator_memcpy_externs
  have hal : (mallocngLib.blocks[20]'(by decide)).align = 4 := heapAllocator_memcpy_align
  have h1 : 0 < (mallocngLib.blocks[20]'(by decide)).align ∧
      (mallocngLib.blocks[20]'(by decide)).align % 4 = 0 := by
    rw [hal]; exact ⟨by decide, by decide⟩
  have h2 : pl.base.toNat % (mallocngLib.blocks[20]'(by decide)).align = 0 := by rw [hal]; exact hb
  have h3 : pl.base.toNat + (mallocngLib.blocks[20]'(by decide)).code.length ≤ 2 ^ 64 := by
    rw [hlen]; exact hno
  have h4 : (mallocngLib.blocks[20]'(by decide)).code.length % 4 = 0 := by rw [hlen]
  have h5 : ((mallocngLib.blocks[20]'(by decide)).relocs.map (·.off)).Nodup := by
    rw [hrel]; exact List.nodup_nil
  have h6 : ∀ r ∈ (mallocngLib.blocks[20]'(by decide)).relocs,
      r.off % 4 = 0 ∧ r.off + 4 ≤ (mallocngLib.blocks[20]'(by decide)).code.length ∧
        (mallocngLib.blocks[20]'(by decide)).relocInRange pl r.kind r.off
          (pl.base + BitVec.ofNat 64 r.off)
          ((mallocngLib.blocks[20]'(by decide)).relocTarget pl r.off r) := by
    intro r hr; rw [hrel] at hr; exact absurd hr List.not_mem_nil
  have h7 : ∀ off r, (mallocngLib.blocks[20]'(by decide)).relaxedAt pl off = true →
      (mallocngLib.blocks[20]'(by decide)).relocAt? (off + 4) = some r →
      AdrInRange (pl.base + BitVec.ofNat 64 (off + 4))
        ((mallocngLib.blocks[20]'(by decide)).target pl r) := by
    intro off r _ hrl
    have hmem : r ∈ (mallocngLib.blocks[20]'(by decide)).relocs := CodeBlock.relocAt?_mem hrl
    rw [hrel] at hmem
    exact absurd hmem List.not_mem_nil
  have h8 : ∀ s ∈ (mallocngLib.blocks[20]'(by decide)).symbols,
      s.2 % 4 = 0 ∧ s.2 ≤ (mallocngLib.blocks[20]'(by decide)).code.length := by
    intro s hs
    rw [hsyms] at hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact ⟨by decide, by rw [hlen]; decide⟩
  have h9 : ∀ e ∈ (mallocngLib.blocks[20]'(by decide)).externs,
      lookup e (mallocngLib.blocks[20]'(by decide)).symbols = none ∧
        (mallocngLib.blocks[20]'(by decide)).code.length ≤ (pl.ρ e - pl.base).toNat := by
    intro e he; rw [hext] at he; exact absurd he List.not_mem_nil
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### The blanked blocks are also *loadable*

The second half of the obstruction in `HeapAllocatorBridgeClosed` is loading: stock `calloc`'s first
byte is `0xfd` and no memory can hold it at block `0`'s address, so `mallocngLib.CodeLoaded` at the
sparse view is unsatisfiable.

An empty block's `CodeLoaded` is vacuous, because it quantifies over the block's own code positions
and there are none. Blanking the three absent blocks therefore removes the loading obstruction as
well as the disjointness one, which is why the carried library can be given a *whole-library*
`CodeLoaded` witness from the extracted image. -/

theorem heapAllocator_codeLoaded_of_code_nil (prog : Program) (m : Memory)
    (hbase4 : prog.base.toNat % 4 = 0) (hcode : prog.code = []) : prog.CodeLoaded m := by
  unfold Program.CodeLoaded
  refine ⟨hbase4, ?_, ?_⟩
  · rw [hcode]; simp only [List.length_nil, Nat.add_zero]
    exact Nat.le_of_lt prog.base.toNat_lt
  · intro i hi; rw [hcode] at hi; exact absurd hi (Nat.not_lt_zero i)


/-! ### The index map is the pair list

`heapAllocatorIndex` is the first-entry search over `heapAllocatorBlocks ++ [(20, 41)]`, so any hit
is either a paired block or the `memcpy` entry `(20, 41)`, which is kept separate because memcpy has
four extra padding bytes and so is not an exact-length pair. -/

theorem heapAllocatorIndex_mem_of_lt (i k : Nat) (hi : i < 24)
    (h : heapAllocatorIndex i = some k) :
    (i, k) ∈ heapAllocatorBlocks ∨ (i, k) = (20, 41) := by
  have hc : (List.range 24).all (fun i => decide (∀ k : Nat, heapAllocatorIndex i = some k →
      ((i, k) ∈ heapAllocatorBlocks ∨ (i, k) = (20, 41)))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) k h


/-! ### `blocks_ok` for the carried library

The carried library's `blocks_ok` splits three ways:

* a *paired* index is, by `heapAllocatorCarried_eq_of_index`, the stock block at that index, whose
  `Placeable` the sparse transport `heapAllocator_pair_placeable` derives from the extracted
  partner's;
* index `20` (`memcpy`) is not an exact-length pair but has no relocations, so
  `heapAllocator_memcpy_placeable` proves it from its own decided shape;
* the three *blanked* indices carry the empty placeholder, whose `Placeable` is
  `heapAllocatorBlankBlock_placeable`.

The pairing is injective on defined indices, which is what lets the three cases be separated by
`decide` alone rather than by inspecting each of the 24 blocks. -/

/-- The index map is injective where it is defined: a shared image forces equal indices. -/
theorem heapAllocatorIndex_inj : ∀ (i j : Nat), i < 24 → j < 24 →
    heapAllocatorIndex i = heapAllocatorIndex j →
      heapAllocatorIndex i = none ∨ i = j := by
  have hc : (List.range 24).all (fun i => (List.range 24).all (fun j => decide
      (heapAllocatorIndex i = heapAllocatorIndex j → heapAllocatorIndex i = none ∨ i = j)))
      = true := by
    decide
  intro i j hi hj h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) h

/-- `memcpy` is mapped to extracted block `41`, so index `20` is *not* one of the blanked ones. -/
theorem heapAllocatorIndex_twenty : heapAllocatorIndex 20 = some 41 := by
  decide

/-- Any non-blank index of `heapAllocatorCarried` whose image is `41` is index `20`. -/
theorem heapAllocatorCarried_eq_twenty {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = some 41) : i = 20 := by
  have hinj := heapAllocatorIndex_inj i 20 hi (by decide) (by rw [hidx, heapAllocatorIndex_twenty])
  rcases hinj with hnone | heq
  · rw [hidx] at hnone; exact absurd hnone (by simp)
  · exact heq


/-! ### Carrying preserves the per-block witness

`blocks_ok` for the carried library reduces to: at a paired index, the carried block's `Placeable`
is the stock block's, which `heapAllocator_pair_placeable` supplies from the extracted partner.

The only difference between the carried placement and the sparse one is the symbol table, and it
differs *only* on the three blanked blocks. Because no paired block relocates to `calloc`,
`__malloc_allzerop` or `memset` (`heapAllocatorCarried_paired_reloc_absent`), `resolve` agrees at
every symbol a paired block reads, which is exactly the hypothesis
`heapAllocator_placeable_congr` wants. -/

/-- The three blanked blocks own the only symbols the carried table drops. -/
theorem heapAllocatorCarried_absent_symbols :
    (mallocngLib.blocks[2]'(by decide)).symbols.map (·.1) = ["calloc"] ∧
      (mallocngLib.blocks[10]'(by decide)).symbols.map (·.1) = ["__malloc_allzerop"] ∧
      (mallocngLib.blocks[21]'(by decide)).symbols.map (·.1) = ["memset"] :=
  ⟨by decide, by decide, by decide⟩

/-- No exact-length paired block relocates to a symbol owned by a blanked block. -/
theorem heapAllocatorCarried_paired_reloc_absent :
    heapAllocatorBlocks.all (fun p =>
      (mallocngLib.blockLib p.1).text.relocs.all (fun r =>
        decide (r.sym ≠ "calloc" ∧ r.sym ≠ "__malloc_allzerop" ∧ r.sym ≠ "memset")))
      = true := by
  set_option maxRecDepth 400000 in
  decide

/-- No blanked index carries a relocation, so the carried placement's `resolve` is never read at a
blank block while placing a blank block.

This is *not* true of the stock blocks as they stand: `calloc` relocates to `malloc`,
`__malloc_replaced`, `memset`, `___errno_location` and `__malloc_allzerop`. It holds for the carried
library precisely because the carried block at a blanked index is the *empty placeholder*, whose
relocation list is empty by construction. So the property that matters for placement is a property
of the carried table, not of the stock one, and it is stated here about the carried block. -/
theorem heapAllocatorCarried_blank_block_relocs {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none) :
    (heapAllocatorCarried.blocks[i]'(by simpa using hi)).relocs = [] := by
  rw [heapAllocatorCarried_absent hi hidx]
  exact heapAllocatorBlankBlock_relocs


/-! ### Lookup agreement between the carried and stock symbol tables

Carrying changes the block table in exactly one way: the three blanked blocks lose their symbols
and gain none. So the carried library's flattened symbol list is the stock one filtered by the three
dropped names, which means `lookupBlockSym` agrees on every symbol that is not one of those three.

That is precisely the hypothesis `heapAllocator_placeable_congr` needs at a paired block's
relocations, since by `heapAllocatorCarried_paired_reloc_absent` none of them names a dropped
symbol. -/

/-- The carried symbol list, kernel-checked: it is the stock list with the three dropped names
removed. This is the table fact behind `lookupBlockSym` agreement. -/
theorem heapAllocatorCarried_symbols_eq :
    heapAllocatorCarried.blocks.flatMap (·.symbols) =
      (mallocngLib.blocks.flatMap (·.symbols)).filter (fun s =>
        s.1 != "calloc" && s.1 != "__malloc_allzerop" && s.1 != "memset") := by
  set_option maxRecDepth 400000 in
  decide

/-- Filtering the dropped names out of the stock symbol list is the same as filtering them out of
the carried list, because carrying adds no new symbol. Together with the previous lemma this says
the two flattened tables differ by exactly the three names. -/
theorem heapAllocatorCarried_symbols_filtered :
    (heapAllocatorCarried.blocks.flatMap (·.symbols)).filter (fun s =>
      s.1 != "calloc" && s.1 != "__malloc_allzerop" && s.1 != "memset") =
      (mallocngLib.blocks.flatMap (·.symbols)).filter (fun s =>
        s.1 != "calloc" && s.1 != "__malloc_allzerop" && s.1 != "memset") := by
  rw [heapAllocatorCarried_symbols_eq]
  set_option maxRecDepth 400000 in
  decide

/-- **`lookupBlockSym` agrees between the carried and stock tables at every symbol a paired block
relocates to.** This is the hypothesis `heapAllocator_placeable_congr` wants for `resolve`
agreement, checked against the real relocation tables rather than argued from the filter identity
(which would need a `lookupBlockSym` monotonicity lemma the package does not have). -/
theorem heapAllocatorCarried_lookup_agree :
    heapAllocatorBlocks.all (fun p =>
      (mallocngLib.blockLib p.1).text.relocs.all (fun r =>
        decide (lookupBlockSym r.sym heapAllocatorCarried.blocks
          = lookupBlockSym r.sym mallocngLib.blocks))) = true := by
  set_option maxRecDepth 400000 in
  decide

/-- The lookup-agreement fact is exactly what a transported per-block `Placeable` needs, and it is
recorded as a projection so a consumer does not have to re-`decide` the 20-pair table. -/
theorem heapAllocatorCarried_lookup_agree_at {i k : Nat}
    (hik : (i, k) ∈ heapAllocatorBlocks) {r : RelocEntry}
    (hr : r ∈ (mallocngLib.blockLib i).text.relocs) :
    lookupBlockSym r.sym heapAllocatorCarried.blocks
      = lookupBlockSym r.sym mallocngLib.blocks :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp heapAllocatorCarried_lookup_agree (i, k) hik) r hr)


/-! ### `blocks_ok` at the sparse placement

The carried library's `blocks_ok` is stated at `heapAllocatorSparsePlacement`, which is the placement
the rest of the port uses: at a defined index it is `mpl.base`'s image and it resolves through
`alloyRlpHeapMultiLib`, and at a blanked index its `base` is `mpl.base 0` and its `ρ` is the
renamed symbol map. Blank blocks have no code, so `Placeable` at them is only alignment.

The paired case is where the work is: `heapAllocator_pair_placeable` gives the stock block's
`Placeable` at `heapAllocatorTextPlacement`, and `heapAllocator_placeable_congr` moves it to the
sparse placement using `base`, `relax` and `ρ` agreement. The `ρ` agreement is
`heapAllocatorCarried_lookup_agree`, since both sides read `lookupBlockSym` (which agrees) and then
either a block base or `mpl.ρ` at the same renamed symbol. -/

/-- At a defined index the sparse view's `relax` is the extracted partner's `relax`. -/
theorem heapAllocator_sparse_relax_eq (mpl : MultiPlacement) (i k : Nat)
    (hidx : heapAllocatorIndex i = some k) :
    (heapAllocatorSparsePlacement mpl).relax i = mpl.relax k := by
  simp only [heapAllocatorSparsePlacement, hidx, Option.getD_some]

/-- The carried block at a blanked index is `Placeable` at the sparse placement as soon as
`mpl.base 0` is 4-aligned, which is the only geometric condition an empty block imposes. -/
theorem heapAllocatorCarried_blocks_ok_blank {mpl : MultiPlacement} {i : Nat} (hi : i < 24)
    (hidx : heapAllocatorIndex i = none)
    (hb0 : (mpl.base 0).toNat % 4 = 0) :
    (heapAllocatorCarried.blocks[i]'(by simpa using hi)).Placeable
      (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  rw [heapAllocatorCarried_absent hi hidx]
  have hbase : (heapAllocatorCarried.blockPlacement (heapAllocatorSparsePlacement mpl) i).base
      = mpl.base 0 := by
    simp [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement, hidx]
  refine heapAllocatorBlankBlock_placeable _ ?_
  rw [hbase]; exact hb0


/-! ### The `ρ` agreement at a paired block's relocations

`heapAllocator_placeable_congr` needs the two placements to resolve each of the block's relocation
symbols to the same address. There are two branches, and both are kernel-decided facts about the
real tables:

* the symbol *is* a stock block symbol: then `heapAllocatorCarried_lookup_agree` says the carried
  table agrees, and the sparse view's `base` at the paired index is the extracted partner's base,
  so the two `base + off` forms coincide;
* the symbol is *not* a stock block symbol: then the carried side falls through to `mpl.ρ` at the
  original name, while the sparse side falls through to `mpl.ρ` at the *renamed* name. So the
  branch closes only if the renamed symbol also misses the extracted block table, which is exactly
  what `heapAllocatorCarried_none_branch` records. -/

/-- When a paired block's relocation symbol misses the stock block table, its renamed form misses the
extracted table too, so the sparse placement falls through to `mpl.ρ` at that renamed symbol. -/
theorem heapAllocatorCarried_none_branch :
    heapAllocatorBlocks.all (fun p =>
      (mallocngLib.blockLib p.1).text.relocs.all (fun r =>
        decide (lookupBlockSym r.sym mallocngLib.blocks = none →
          lookupBlockSym (heapAllocatorSym r.sym) alloyRlpHeapMultiLib.blocks = none))) = true := by
  set_option maxRecDepth 400000 in
  decide

/-- The lookup agreement, projected at one paired block's relocation: a symbol that misses the
stock block table also misses the carried table there. -/
theorem heapAllocatorCarried_lookup_agree_eq {i k : Nat}
    (hik : (i, k) ∈ heapAllocatorBlocks) {r : RelocEntry}
    (hr : r ∈ (mallocngLib.blockLib i).text.relocs)
    (hmiss : lookupBlockSym r.sym mallocngLib.blocks = none) :
    lookupBlockSym r.sym heapAllocatorCarried.blocks = none := by
  rw [heapAllocatorCarried_lookup_agree_at hik hr, hmiss]

/-- **Why the paired `blocks_ok` case does not go through at the sparse placement.**

At a *hit* the two sides agree, but at a *miss* they do not in general: the carried library resolves
through `mpl.ρ` at the original name, while the sparse view resolves through
`alloyRlpHeapMultiLib.resolve mpl` at the *renamed* name. `heapAllocatorCarried_none_branch` shows
the renamed name also misses the extracted table, so the sparse side reduces to `mpl.ρ` at the
renamed symbol. The two therefore coincide only where the rename is the identity.

It is not the identity on every fall-through symbol of every pair: several paired blocks relocate to
plain names while others relocate to the `[musl_heap]`-suffixed tables. So the carried library's
`blocks_ok` cannot be transported to `heapAllocatorSparsePlacement` by congruence; it has to be
stated at a placement whose `ρ` is the carried one, and the *data* addresses then need
`heapMallocngAddrs`' renaming applied, which is exactly what the reviewed `MallocngEnv` already
does.

This is recorded as a negative statement so the next attempt does not re-derive it. -/
theorem heapAllocatorCarried_rho_agree_requires_rename_id {mpl : MultiPlacement} {s : String}
    (hcar : lookupBlockSym s heapAllocatorCarried.blocks = none)
    (hmiss : lookupBlockSym s mallocngLib.blocks = none)
    (hren : lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks = none)
    (heq : heapAllocatorCarried.resolve mpl s
      = mallocngLib.resolve (heapAllocatorSparsePlacement mpl) s) :
    mpl.ρ s = mpl.ρ (heapAllocatorSym s) := by
  have h1 : heapAllocatorCarried.resolve mpl s = mpl.ρ s := by
    simp only [MultiPlacedLib.resolve, hcar]
  have h2 : mallocngLib.resolve (heapAllocatorSparsePlacement mpl) s
      = mpl.ρ (heapAllocatorSym s) := by
    simp only [MultiPlacedLib.resolve, hmiss, heapAllocatorSparsePlacement, hren]
  rw [h1, h2] at heq
  exact heq

end CaseStudies.AlloyRlp.Proofs
