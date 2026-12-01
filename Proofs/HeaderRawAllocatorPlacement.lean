module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPlaced
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

set_option maxHeartbeats 12000000
set_option maxRecDepth 400000

/-- The retained allocator/memcpy blocks have the same templates in Tier B
and Tier C; the surrounding Rust blocks are deliberately not transported. -/
def rawAllocatorHeapBlocks : List (Nat × Nat) :=
  [(41,19),(42,20),(43,21),(44,22),(45,23),(46,24),(47,25),
   (48,26),(49,27),(50,28),(51,29),(52,30),(53,31),(54,32),
   (55,33),(56,34),(57,35),(58,36),(59,37),(61,38),(62,39)]

def rawAllocatorHeapIndex (i : Nat) : Nat :=
  if i = 61 then 38 else if i = 62 then 39 else if 41 ≤ i ∧ i ≤ 59 then i - 22 else 0

/-- An index adapter for the sole placement-indexed allocator bundle.
It makes no whole-Tier-B placement or loading claim. -/
def rawAllocatorHeapPlacement (mpl : MultiPlacement) : MultiPlacement where
  base i := mpl.base (rawAllocatorHeapIndex i)
  ρ := mpl.ρ
  relax i := mpl.relax (rawAllocatorHeapIndex i)
  b2b i := mpl.b2b (rawAllocatorHeapIndex i)
  undefWeak := mpl.undefWeak

/-- The public Spec adapter is exactly the adapter used by the actual
allocator-block loading and execution proofs. -/
theorem raw_allocator_heap_placement_spec (mpl : MultiPlacement) :
    CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl = rawAllocatorHeapPlacement mpl := rfl

theorem raw_allocator_heap_index_spec (i : Nat) :
    CaseStudies.AlloyRlp.rawAllocatorHeapIndex i = rawAllocatorHeapIndex i := rfl

def rawAllocatorResolveCheck (s : String) : Bool :=
  match lookupBlockSym s alloyRlpHeapMultiLib.blocks,
      lookupBlockSym s alloyRlpTierCHeapMultiLib.blocks with
  | none, none => true
  | some (i, off), some (k, off') => decide (rawAllocatorHeapIndex i = k ∧ off = off')
  | _, _ => false

/-- The global extern-name inventory is not consulted by code patching or
hook-free execution. Both extractions retain their own inventory. -/
def rawAllocatorText (blk : CodeBlock) : CodeBlock := { blk with externs := [] }

theorem raw_allocator_text_patched (blk : CodeBlock) (pl : Placement) :
    (rawAllocatorText blk).patched pl = blk.patched pl := rfl

theorem raw_allocator_templates :
    rawAllocatorHeapBlocks.all (fun p =>
      decide (rawAllocatorHeapIndex p.1 = p.2) &&
      decide (rawAllocatorText (alloyRlpHeapMultiLib.blockLib p.1).text =
        rawAllocatorText (alloyRlpTierCHeapMultiLib.blockLib p.2).text) &&
      decide ((alloyRlpHeapMultiLib.blockLib p.1).text.weakRefs = []) &&
      (alloyRlpHeapMultiLib.blockLib p.1).text.relocs.all (fun r =>
        decide (lookup r.sym (alloyRlpHeapMultiLib.blockLib p.1).text.symbols = none) &&
        rawAllocatorResolveCheck r.sym)) = true := by decide

theorem raw_allocator_resolve (mpl : MultiPlacement) (s : String)
    (hc : rawAllocatorResolveCheck s = true) :
    alloyRlpHeapMultiLib.resolve (rawAllocatorHeapPlacement mpl) s =
      alloyRlpTierCHeapMultiLib.resolve mpl s := by
  unfold rawAllocatorResolveCheck at hc
  unfold MultiPlacedLib.resolve
  cases hs : lookupBlockSym s alloyRlpHeapMultiLib.blocks with
  | none =>
    cases hd : lookupBlockSym s alloyRlpTierCHeapMultiLib.blocks with
    | none => rfl
    | some p => simp [hs, hd] at hc
  | some p =>
    rcases p with ⟨i, off⟩
    cases hd : lookupBlockSym s alloyRlpTierCHeapMultiLib.blocks with
    | none => simp [hs, hd] at hc
    | some p =>
      rcases p with ⟨k, off'⟩
      have he : rawAllocatorHeapIndex i = k ∧ off = off' := by
        simpa only [hs, hd, decide_eq_true_eq] using hc
      simp only [rawAllocatorHeapPlacement, he.1, he.2]

theorem raw_allocator_patched (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ rawAllocatorHeapBlocks) :
    (alloyRlpHeapMultiLib.blockLib i).text.patched
        (alloyRlpHeapMultiLib.blockPlacement (rawAllocatorHeapPlacement mpl) i) =
      (alloyRlpTierCHeapMultiLib.blockLib k).text.patched
        (alloyRlpTierCHeapMultiLib.blockPlacement mpl k) := by
  have hc := List.all_eq_true.mp raw_allocator_templates (i,k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨hi, ht⟩, hw⟩, hr⟩
  rw [← raw_allocator_text_patched (alloyRlpHeapMultiLib.blockLib i).text,
    ← raw_allocator_text_patched (alloyRlpTierCHeapMultiLib.blockLib k).text, ← ht]
  apply heapAllocator_patched_congr
  · simp only [MultiPlacedLib.blockPlacement, rawAllocatorHeapPlacement, hi]
  · simp only [MultiPlacedLib.blockPlacement, rawAllocatorHeapPlacement, hi]
  · exact hw
  · intro r hm; exact (hr r hm).1
  · intro r hm
    exact raw_allocator_resolve mpl r.sym (hr r hm).2

theorem raw_allocator_heap_base (mpl : MultiPlacement) (i k : Nat)
    (hik : (i,k) ∈ rawAllocatorHeapBlocks) :
    (rawAllocatorHeapPlacement mpl).base i = mpl.base k := by
  have hc := List.all_eq_true.mp raw_allocator_templates (i,k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  change mpl.base (rawAllocatorHeapIndex i) = mpl.base k
  rw [hc.1.1.1]

theorem raw_allocator_block_bounds :
    rawAllocatorHeapBlocks.all (fun p => decide (p.2 < alloyRlpTierCHeapMultiLib.blocks.length)) = true := by decide

/-- Only retained allocator blocks are loaded; no whole-Tier-B CodeLoaded
assertion or fabricated missing block is required. -/
theorem raw_allocator_heap_loaded {mpl : MultiPlacement} {m : Memory}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) (i k : Nat)
    (hik : (i,k) ∈ rawAllocatorHeapBlocks) :
    (alloyRlpHeapMultiLib.blockProgram (rawAllocatorHeapPlacement mpl) i).CodeLoaded m := by
  have hb := List.all_eq_true.mp raw_allocator_block_bounds (i,k) hik
  exact (hcl k (of_decide_eq_true hb)).of_base_code
    (raw_allocator_heap_base mpl i k hik) (raw_allocator_patched mpl i k hik)

theorem raw_allocator_stock_pairs :
    heapAllocatorBlocks.all (fun p => decide ((p.2, rawAllocatorHeapIndex p.2) ∈ rawAllocatorHeapBlocks)) = true := by decide

/-- Discharge exactly the stock support list required by the reviewed hAlloc
bundle, from the real Tier C extracted image. -/
theorem raw_allocator_stock_loaded {mpl : MultiPlacement} {m : Memory}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) :
    heapStockLoaded (rawAllocatorHeapPlacement mpl) heapAllocatorStockIndices m := by
  intro i hi
  rcases List.mem_append.mp hi with hm | hm
  · obtain ⟨⟨j,k⟩, hjk, he⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    have hpair := of_decide_eq_true (List.all_eq_true.mp raw_allocator_stock_pairs (i,k) hjk)
    have oldLoaded := raw_allocator_heap_loaded hcl k (rawAllocatorHeapIndex k) hpair
    have hc := List.all_eq_true.mp heapAllocator_sparse_certificates (i,k) hjk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact oldLoaded.of_base_code
      (heapAllocator_sparse_base (rawAllocatorHeapPlacement mpl) i k hc.1)
      (heapAllocator_sparse_patched (rawAllocatorHeapPlacement mpl) i k hjk)
  · have he : i = 20 := by simpa only [List.mem_singleton] using hm
    subst i
    apply heapAllocator_codeLoaded_prefix (raw_allocator_heap_loaded hcl 41 19 (by decide))
      (heapAllocator_sparse_base (rawAllocatorHeapPlacement mpl) 20 41 (by decide)) 396
    exact heapAllocator_memcpy_prefix _ _

end CaseStudies.AlloyRlp.Proofs.Raw
