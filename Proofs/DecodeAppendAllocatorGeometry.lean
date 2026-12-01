module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorPlacement
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarried

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Syntactic placement obligations for the actual retained Tier C blocks.
These inspect real code, relocation shapes, bounds and symbol tables. -/
theorem appendAllocator_geometry_certificates :
    heapAllocatorBlocks.all (fun p =>
      heapAllocatorTextCheck (mallocngLib.blockLib p.1).text
        (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex p.2)).text &&
      heapAllocatorPlaceCheck (mallocngLib.blockLib p.1).text
        (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex p.2)).text) = true := by
  decide

/-- The stock relocation target agrees with the real Tier C target at every
retained relocation, for arbitrary caller placements and relaxation flags. -/
theorem appendAllocator_stock_targets (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) (r : RelocEntry)
    (hr : r ∈ (mallocngLib.blockLib i).text.relocs) :
    (mallocngLib.blockLib i).text.target
        (mallocngLib.blockPlacement
          (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i) r =
      (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex k)).text.target
        (alloyRlpTierCHeapMultiLib.blockPlacement mpl (appendAllocatorIndex k))
        (heapAllocatorReloc r) := by
  rw [heapAllocator_sparse_targets (appendAllocatorHeapPlacement mpl) i k hik r hr]
  have hc := List.all_eq_true.mp appendAllocator_certificates (i, k) (List.mem_append_left _ hik)
  simp only [appendAllocatorBlockCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  rcases hc with ⟨⟨_, _, _, hrel, hsym, _, _, hlocal⟩, hresolve⟩
  have hs := List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hs
  have hm : heapAllocatorReloc r ∈ (alloyRlpHeapMultiLib.blockLib k).text.relocs := by
    rw [← hs.1.1.1.1.1.2]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hn := hlocal _ hm
  have hn' : lookup (heapAllocatorReloc r).sym
      (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex k)).text.symbols = none := by
    rw [← hsym]
    exact hn
  simp only [CodeBlock.target, CodeBlock.resolve, hn, hn', MultiPlacedLib.blockPlacement]
  exact congrArg (fun t => addSignedAddr t (heapAllocatorReloc r).addend)
    (appendAllocator_resolve mpl (heapAllocatorReloc r).sym (hresolve _ hm))

/-- Every paired stock block is geometrically valid at the actual Tier C
addresses, using the checked symbol and relocation transports. -/
theorem appendAllocator_stock_placeable {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (mallocngLib.blockLib i).text.Placeable
      (mallocngLib.blockPlacement
        (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i) := by
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hc := List.all_eq_true.mp appendAllocator_certificates (i, k) (List.mem_append_left _ hik)
  simp only [appendAllocatorBlockCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo := hc.1.1
  have hhi := hc.1.2.1
  have hj : appendAllocatorIndex k < alloyRlpTierCHeapMultiLib.blocks.length := by
    change appendAllocatorIndex k < 48
    unfold appendAllocatorIndex
    split <;> omega
  have hg := List.all_eq_true.mp appendAllocator_geometry_certificates (i, k) hik
  simp only [Bool.and_eq_true] at hg
  apply heapAllocator_placeable_transport
    (pl := mallocngLib.blockPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i)
    (ql := alloyRlpTierCHeapMultiLib.blockPlacement mpl (appendAllocatorIndex k)) hg.1 hg.2
  · change (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base i =
      mpl.base (appendAllocatorIndex k)
    rw [heapAllocator_sparse_base (appendAllocatorHeapPlacement mpl) i k hs.1]
    simp [MultiPlacedLib.blockPlacement, appendAllocatorHeapPlacement, hlo, hhi]
  · simp [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement, hs.1,
      appendAllocatorHeapPlacement, hlo, hhi]
  · exact appendAllocator_stock_targets mpl i k hik
  · exact (alloyRlpTierCHeapMultiLib.placeable_blockLib hj hp).text

/-- The actual memcpy block has the stock prefix plus a padding word. -/
theorem appendAllocator_stock_memcpy_placeable {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    (mallocngLib.blockLib 20).text.Placeable
      (mallocngLib.blockPlacement
        (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 20) := by
  have hd := (alloyRlpTierCHeapMultiLib.placeable_blockLib (i := 19) (by decide) hp).text
  have ha : (mpl.base 19).toNat % 16 = 0 := hd.base_aligned
  have hn : (mpl.base 19).toNat + 400 ≤ 2^64 := hd.no_wrap
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · change (mpl.base 19).toNat % 4 = 0
    omega
  · change (mpl.base 19).toNat + 396 ≤ 2^64
    omega
  · intro r hr
    change r ∈ [] at hr
    nomatch hr
  · intro off r hr
    simp [CodeBlock.relaxedAt, CodeBlock.relaxableAt, CodeBlock.relocAt?,
      mallocngLib, mallocng_blk20_memcpy, MultiPlacedLib.blockLib] at hr
  · decide
  · intro e he
    change e ∈ [] at he
    nomatch he

end CaseStudies.AlloyRlp.Proofs
