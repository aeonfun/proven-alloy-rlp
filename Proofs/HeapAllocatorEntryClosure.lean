module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBridgeClosed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The reachable allocator set of `decode_vec_u8` stays inside the paired blocks

The three absent stock blocks are only called by stock `calloc` (2), which is not on the decoder's
path: the decoder allocates through `malloc` (44), grows through `realloc` (52) and releases through
`free` (43). This module checks, as kernel-decided facts about the actual extracted object, that the
direct call/jump closure of those three entries stays inside the 21 blocks that are paired with
stock code (the 20 exact-length matches plus the memcpy prefix).

That is the concrete side condition a restricted `CodeLoaded` transport over the extracted block set
needs, and it is the reason the absent blocks cannot hide a reachable path from these entries. It is
a static closure fact: it does not claim anything about indirect branches or returns, which the
existing `HeapAllocatorSparse`/`HeapAbsentBlocks` modules already scope out. -/

/-- Direct call/jump symbol targets of extracted block `i`. -/
def heapEntryCallSyms (i : Nat) : List String :=
  ((alloyRlpHeapMultiLib.blockLib i).text.relocs.filter
    (fun r => r.kind == .call26 || r.kind == .jump26)).map (·.sym)

/-- Direct call/jump successor block indices of extracted block `i`. -/
def heapEntrySuccs (i : Nat) : List Nat :=
  (heapEntryCallSyms i).filterMap fun s =>
    (lookupBlockSym s alloyRlpHeapMultiLib.blocks).map (·.1)

/-- Bounded breadth-first closure over the extracted block graph. `fuel` strictly decreases on
every step, so this is structurally recursive and kernel-reduces; `fuel = 4096` is far above the
73-block object size, so the computed set has stabilised. -/
def heapEntryClosureAux : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | fuel + 1, frontier, seen =>
    match frontier with
    | [] => seen
    | i :: rest =>
      if seen.contains i then heapEntryClosureAux fuel rest seen
      else heapEntryClosureAux fuel (rest ++ heapEntrySuccs i) (seen ++ [i])

/-- The direct-call closure of a list of entry blocks. -/
def heapEntryClosure (entries : List Nat) : List Nat :=
  heapEntryClosureAux 4096 entries []

/-- The 21 extracted blocks paired with stock code: the twenty exact-length matches plus the
memcpy prefix block `41`. -/
def heapPairedBlocks : List Nat := heapAllocatorHeapIndices

/-- The paired set is exactly the retained stock index list, mapped through the pairing. -/
theorem heapPairedBlocks_eq : heapPairedBlocks = heapAllocatorHeapIndices := rfl

theorem heapPairedBlocks_length : heapPairedBlocks.length = 21 := by decide

/-- The `malloc` entry closure. -/
theorem heapEntryClosure_malloc :
    heapEntryClosure [44] =
      [44, 49, 62, 42, 55, 47, 61, 59, 48, 56, 54, 41, 57] := by decide

/-- The `realloc` entry closure. -/
theorem heapEntryClosure_realloc :
    heapEntryClosure [52] =
      [52, 53, 49, 41, 46, 42, 58, 62, 55, 47, 61, 59, 48, 45, 56, 54, 57] := by decide

/-- The `free` entry closure. -/
theorem heapEntryClosure_free :
    heapEntryClosure [43] = [43, 46, 45, 62, 42, 59, 61, 54, 56] := by decide

/-- The union closure of the three decoder entries, including the two one-word trampolines. Its 19
members are exactly the paired blocks the decoder can reach. -/
theorem heapEntryClosure_decoder :
    heapEntryClosure [43, 44, 52] =
      [43, 44, 52, 46, 49, 53, 45, 62, 42, 59, 61, 55, 47, 48, 41, 58, 54, 56, 57] := by
  decide

/-- Every reachable block of the decoder's three allocator entries is one of the paired blocks. -/
theorem heapEntryClosure_decoder_subset :
    (heapEntryClosure [43, 44, 52]).all
      (fun i => heapPairedBlocks.contains i) = true := by
  decide

/-- The closure has 19 distinct blocks, all of them paired. -/
theorem heapEntryClosure_decoder_length :
    (heapEntryClosure [43, 44, 52]).length = 19 := by decide

/-- None of the three absent stock blocks corresponds to an extracted block at all, so no extracted
successor can be one of them. -/
theorem heapEntryClosure_absent_unreachable :
    lookupBlockSym "calloc" alloyRlpHeapMultiLib.blocks = none ∧
    lookupBlockSym "__malloc_allzerop" alloyRlpHeapMultiLib.blocks = none ∧
    lookupBlockSym "memset" alloyRlpHeapMultiLib.blocks = none := by
  refine ⟨by decide, by decide, by decide⟩

/-- The paired set is exactly the closure's support: no reachable block falls outside it, so the
restricted `CodeLoaded` transport only has to cover these 21 blocks. -/
theorem heapEntryClosure_subset_paired :
    (heapEntryClosure [43, 44, 52]).all (fun i => heapPairedBlocks.contains i) = true ∧
    heapPairedBlocks.length = 21 := by
  refine ⟨by decide, by decide⟩

/-- `calloc` itself is still extractable as stock block `2`; the point is that it is *not* in the
decoder's reachable set. This pair of facts is what makes the exclusion meaningful rather than
vacuous: stock does have a `calloc` block, and the decoder never reaches it. -/
theorem heapEntryClosure_calloc_not_reached :
    (mallocngLib.blocks[2]'(by decide)).code.length = 224 ∧
    (heapEntryClosure [43, 44, 52]).all (fun i => i ≠ 2) = true ∧
    (heapEntryClosure [43, 44, 52]).all (fun i => i ≠ 10) = true ∧
    (heapEntryClosure [43, 44, 52]).all (fun i => i ≠ 21) = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Stock-side closure certificate: every direct call/jump relocation in every retained stock
block resolves to another retained stock block. Unlike a `filterMap` closure, this fails on
unknown symbols and on references to discarded blocks; no missing edge is silently dropped.
This is a static support fact, not a semantic execution/return or upstream-proof transport. -/
theorem heapAllocatorStock_support_closed :
    (heapAllocatorStockIndices.all fun i =>
      (mallocngLib.blockLib i).text.relocs.all fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        match lookupBlockSym r.sym mallocngLib.blocks with
        | some (j, _) => heapAllocatorStockIndices.contains j
        | none => false) = true := by
  decide

/-- The support really contains all three stock entries and excludes all three discarded blocks.
These are stock indices, not the similarly numbered indices of the extracted image. -/
theorem heapAllocatorStock_support_shape :
    ([4, 13, 3].all fun i => heapAllocatorStockIndices.contains i) = true ∧
      ([2, 10, 21].all fun i => !heapAllocatorStockIndices.contains i) = true := by
  exact ⟨by decide, by decide⟩

end CaseStudies.AlloyRlp.Proofs
