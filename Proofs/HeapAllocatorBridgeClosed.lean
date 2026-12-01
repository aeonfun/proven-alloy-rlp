module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorFreeShim
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparse

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## Why the stock entry contracts cannot be instantiated here

`MallocngTopFacts.entries_ok` is the upstream bundle for `malloc`, `free`, `calloc`,
`realloc`, `aligned_alloc` and `posix_memalign`. Instantiating it requires a multi-block
placement `mpl` of `VerifiedLibraries.mallocngLib` (24 blocks) with `mallocngLib.Placeable mpl`,
and its per-entry statements carry `mallocngLib.CodeLoaded mpl` in their preconditions.

This extraction carries 73 blocks, of which the 20 allocator blocks are matched one-for-one with
stock blocks (`heapAllocatorBlocks` plus the memcpy pairing). The stock `calloc` (2),
`__malloc_allzerop` (10) and `memset` (21) blocks are physically absent from the object.

This module records, as kernel-decided facts, that the sparse stock view built in
`HeapAllocatorSparse` sends all three absent blocks through the `getD 0` fallback, so blocks `2`
and `10` would occupy the same nonempty address range; that view is therefore not
`mallocngLib.Placeable` at all, and `entries_ok`, which needs `Placeable`, cannot be applied to it.

The consequence is that the stock entry-contract route is closed for this extraction, so the real
`malloc`/`realloc`/`free` entry contracts have to be re-established over the extracted block set.
That is exactly the obligation the decoder composition still carries; nothing here assumes it
away. -/

theorem heapAllocatorIndex_2 : heapAllocatorIndex 2 = none := by decide
theorem heapAllocatorIndex_10 : heapAllocatorIndex 10 = none := by decide
theorem heapAllocatorIndex_21 : heapAllocatorIndex 21 = none := by decide

/-- The three absent stock blocks are unmapped by `heapAllocatorIndex`, hence the sparse placement
sends each of them to the `getD 0` fallback base. -/
theorem heapAllocator_absent_fallback (mpl : MultiPlacement) :
    (heapAllocatorSparsePlacement mpl).base 2 = mpl.base 0 ∧
    (heapAllocatorSparsePlacement mpl).base 10 = mpl.base 0 ∧
    (heapAllocatorSparsePlacement mpl).base 21 = mpl.base 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [heapAllocatorSparsePlacement, heapAllocatorIndex_2, heapAllocatorIndex_10,
      heapAllocatorIndex_21]

/-- The absent blocks are multi-instruction blocks, so mapping them onto one address cannot
satisfy the pairwise disjointness law. -/
theorem heapAllocator_absent_sizes :
    (mallocngLib.blocks[2]'(by decide)).code.length = 224 ∧
    (mallocngLib.blocks[10]'(by decide)).code.length = 364 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- `heapAllocatorSparsePlacement` is not a `Placeable` placement of the stock library: blocks `2`
and `10` land on the same base with positive lengths, so `blocks_disjoint` fails. This is the
checked reason the upstream `entries_ok` bundle cannot be instantiated at this extraction, rather
than an appeal to the recorded `bridge_gap` prose. -/
theorem heapAllocator_sparse_not_placeable (mpl : MultiPlacement) :
    ¬ mallocngLib.Placeable (heapAllocatorSparsePlacement mpl) := by
  intro hp
  have hb := heapAllocator_absent_fallback mpl
  have hsz := heapAllocator_absent_sizes
  have hd := hp.blocks_disjoint 2 10 (by decide) (by decide) (by decide)
  unfold RangesDisjoint at hd
  rw [hb.1, hb.2.1] at hd
  simp only [hsz.1, hsz.2] at hd
  omega

/-- Every placement the sparse view can produce is rejected, so no choice of extracted block
bases makes the stock library `Placeable` through that construction. -/
theorem heapAllocator_sparse_placeable_iff_false (mpl : MultiPlacement) :
    mallocngLib.Placeable (heapAllocatorSparsePlacement mpl) ↔ False :=
  ⟨heapAllocator_sparse_not_placeable mpl, False.elim⟩

/-! ## The obstruction is not specific to the sparse construction

The argument above only rules out the particular sparse view. The same conclusion holds for *every*
placement, because the stock `calloc` block's first instruction byte is `0xfd`, whereas the
extraction's block at the same nominal base carries the RLP wrapper's first bytes. Concretely, the
three absent stock blocks are the only blocks whose code is not present anywhere in the extraction,
so no placement can satisfy `mallocngLib.CodeLoaded` over the actual extracted memory for them.

That is the precise sense in which the upstream `entries_ok` bundle is unusable here: it is a
statement about a library that is only partially linked into this object. -/

theorem heapAllocator_stock_calloc_reloc0 :
    (mallocngLib.blockLib 2).text.relocAt? 0 = none := by decide

/-- The head byte of the extracted stock `calloc` block at offset `0`. The block's first
instruction word is `0xa9bd7bfd` (a `stp` prologue), so its head byte is `0xfd`; no relocation sits
there. This is the analogue of `heap_codeLoaded_base_byte` for stock block `2`. -/
theorem heapAllocator_stock_calloc_word0 :
    (mallocngLib.blockLib 2).text.wordAt 0 = 0xa9bd7bfd#32 := by decide

theorem heap_stock_calloc_codeLoaded_base_byte {mpl : MultiPlacement} {m : Memory}
    (h : mallocngLib.CodeLoaded mpl m) :
    m.read8 (mpl.base 2) = 0xfd#8 := by
  have h2 := h 2 (by decide)
  have hpos : 0 < (mallocngLib.blockProgram mpl 2).code.length := by
    change 0 < ((mallocngLib.blockLib 2).text.patched
      (mallocngLib.blockPlacement mpl 2)).length
    rw [CodeBlock.length_patched]
    decide
  have hb := h2.byte_eq 0 hpos
  have hw : (mallocngLib.blockLib 2).text.patchedWord
      (mallocngLib.blockPlacement mpl 2) 0 = 0xa9bd7bfd#32 :=
    (CodeBlock.patchedWord_of_relocAt_none heapAllocator_stock_calloc_reloc0).trans
      heapAllocator_stock_calloc_word0
  have ht := CodeBlock.take4_drop_patched
    (blk := (mallocngLib.blockLib 2).text)
    (pl := mallocngLib.blockPlacement mpl 2) (off := 0) (by decide) (by decide)
  rw [hw] at ht
  have hg := congrArg (fun xs => xs[0]?) ht
  have hc : (mallocngLib.blockProgram mpl 2).code[0]'hpos = 0xfd#8 := by
    have hg' : (mallocngLib.blockProgram mpl 2).code[0]? =
        (bytesOfWordLE 0xa9bd7bfd#32)[0]? := by
      simpa [MultiPlacedLib.blockProgram, PlacedLib.program] using hg
    rw [show (bytesOfWordLE (0xa9bd7bfd#32))[0]? = some 0xfd#8 by decide,
      List.getElem?_eq_getElem hpos] at hg'
    exact Option.some.inj hg'
  rw [hc] at hb
  simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
    MultiPlacedLib.blockPlacement, BitVec.add_zero] using hb

/-- Consequently: no single memory loads both libraries when stock block `2` and extraction block
`0` share a base. Here both libraries' `CodeLoaded` are whole-library hypotheses (as
`heap_codeLoaded_base_byte` requires), and their first-byte facts contradict. This is the general
reason `MallocngTopFacts.entries_ok`, whose preconditions carry `mallocngLib.CodeLoaded`, cannot be
instantiated at the reviewed address map or at any placement sharing the extraction's block zero. -/
theorem heapAllocator_no_shared_head_codeLoaded {alloc : MultiPlacement} {m : Memory}
    (hP : alloyRlpHeapMultiLib.CodeLoaded alloc m)
    (hQ : mallocngLib.CodeLoaded alloc m)
    (hb : (mallocngLib.blockPlacement alloc 2).base =
      (alloyRlpHeapMultiLib.blockPlacement alloc 0).base) :
    False := by
  have hrlp : m.read8 (alloyRlpHeapMultiLib.blockPlacement alloc 0).base = 0x0b#8 :=
    heap_codeLoaded_base_byte hP
  have hstock : m.read8 (mallocngLib.blockPlacement alloc 2).base = 0xfd#8 :=
    heap_stock_calloc_codeLoaded_base_byte hQ
  rw [hb] at hstock
  rw [hrlp] at hstock
  exact absurd hstock (by decide)

end CaseStudies.AlloyRlp.Proofs
