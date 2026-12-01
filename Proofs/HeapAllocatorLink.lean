module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparse

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries

set_option maxHeartbeats 8000000

/-- Syntactic source-block obligations not implied just by relocated byte
equality. Externs in these stock block definitions are empty. -/
def heapAllocatorPlaceCheck (src dst : CodeBlock) : Bool :=
  decide (src.align = dst.align) &&
  decide ((src.relocs.map RelocEntry.off).Nodup) &&
  src.relocs.all (fun r => decide (r.off % 4 = 0 ∧ r.off + 4 ≤ src.code.length)) &&
  src.symbols.all (fun s => decide (s.2 % 4 = 0 ∧ s.2 ≤ src.code.length)) &&
  decide (src.externs = [])

theorem heapAllocator_link_certificates :
    heapAllocatorBlocks.all (fun p => heapAllocatorPlaceCheck
      (mallocngLib.blockLib p.1).text (alloyRlpHeapMultiLib.blockLib p.2).text) = true := by
  decide

theorem heapAllocator_shape_at {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (off : Nat)
    (ha : off % 4 = 0) (hb : off + 4 ≤ src.code.length) :
    heapAllocatorLinkShape src off = heapAllocatorLinkShape dst off := by
  have h := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  have he : 4 * (off / 4) = off := by omega
  simpa only [he] using h.2 (off / 4) (by omega)

/-- Transport a valid linker placement, not just patched bytes. All range
checks are retained, including relaxation at arbitrary linker-selected sites.
No global injectivity of symbol renaming is required. -/
theorem heapAllocator_placeable_transport {src dst : CodeBlock} {pl ql : Placement}
    (hc : heapAllocatorTextCheck src dst = true)
    (hp : heapAllocatorPlaceCheck src dst = true)
    (hb : pl.base = ql.base) (hf : pl.relax = ql.relax)
    (ht : ∀ r ∈ src.relocs, src.target pl r = dst.target ql (heapAllocatorReloc r))
    (hd : dst.Placeable ql) : src.Placeable pl := by
  have hx := hc
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hx
  rcases hx with ⟨⟨⟨⟨⟨⟨hcode, hrel⟩, _hsw⟩, _hdw⟩, hsn⟩, hdn⟩, _hshape⟩
  have hy := hp
  simp only [heapAllocatorPlaceCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hy
  rcases hy with ⟨⟨⟨⟨halign, hnodup⟩, hbounds⟩, hsyms⟩, hext⟩
  have hlen : src.code.length = dst.code.length := congrArg List.length hcode
  have hmem (r : RelocEntry) (hr : r ∈ src.relocs) :
      heapAllocatorReloc r ∈ dst.relocs := by
    rw [← hrel]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  have hnext (r : RelocEntry) (hr : r ∈ src.relocs) :
      src.b2bNext? r = none ∧ dst.b2bNext? (heapAllocatorReloc r) = none := by
    constructor
    · simp [CodeBlock.b2bNext?, hsn r hr]
    · simp [CodeBlock.b2bNext?, hdn _ (hmem r hr)]
  refine ⟨by simpa only [halign] using hd.align_pos,
    by simpa only [hb, halign] using hd.base_aligned,
    by simpa only [hb, hlen] using hd.no_wrap,
    by simpa only [hlen] using hd.len_aligned,
    hnodup, ?_, ?_, hsyms, ?_⟩
  · intro r hr
    have hs := hbounds r hr
    refine ⟨hs.1, hs.2, ?_⟩
    have hd' := (hd.relocs_ok (heapAllocatorReloc r) (hmem r hr)).2.2
    have sh := heapAllocator_shape_at hc r.off hs.1 hs.2
    have sp := heapAllocator_shape_at hc (r.off - 4) (by omega) (by omega)
    have hg := congrArg (fun p => p.2.1) sh
    have htls := congrArg (fun p => p.2.2) sh
    have hgp := congrArg (fun p => p.2.1) sp
    simp only [heapAllocatorLinkShape] at hg htls hgp
    have hst : src.relocTarget pl r.off r = src.target pl r := by
      simp only [CodeBlock.relocTarget, (hnext r hr).1, ite_self]
    have hdt : dst.relocTarget ql (heapAllocatorReloc r).off (heapAllocatorReloc r) =
        dst.target ql (heapAllocatorReloc r) := by
      simp only [CodeBlock.relocTarget, (hnext r hr).2, ite_self]
    rw [hdt] at hd'
    rw [hst]
    have hrange : ∀ kind place target,
        src.relocInRange pl kind r.off place target =
          dst.relocInRange ql kind r.off place target := by
      intro kind place target
      cases kind <;> simp only [CodeBlock.relocInRange, hf, hg, htls, hgp]
    rw [hrange, hb, ht r hr]
    exact hd'
  · intro off r hrelaxed hr
    have hsome : ∃ r0, src.relocAt? off = some r0 := by
      cases he : src.relocAt? off with
      | none => simp [CodeBlock.relaxedAt, CodeBlock.relaxableAt, he] at hrelaxed
      | some r0 => exact ⟨r0, rfl⟩
    obtain ⟨r0, hr0⟩ := hsome
    have hm0 := CodeBlock.relocAt?_mem hr0
    have ho := CodeBlock.relocAt?_off hr0
    have hs := hbounds r0 hm0
    rw [ho] at hs
    have sh := congrArg Prod.fst (heapAllocator_shape_at hc off hs.1 hs.2)
    simp only [heapAllocatorLinkShape] at sh
    have hrelaxed' : dst.relaxedAt ql off = true := by
      simpa only [CodeBlock.relaxedAt, sh, hf] using hrelaxed
    have hr' : dst.relocAt? (off + 4) = some (heapAllocatorReloc r) := by
      rw [heapAllocator_relocAt hrel (off + 4), hr]
      rfl
    have ht' := ht r (CodeBlock.relocAt?_mem hr)
    simpa only [hb, ht'] using hd.relaxed_ok off (heapAllocatorReloc r) hrelaxed' hr'
  · intro e he
    rw [hext] at he
    nomatch he

theorem heapAllocator_sparse_targets (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) (r : RelocEntry)
    (hr : r ∈ (mallocngLib.blockLib i).text.relocs) :
    (mallocngLib.blockLib i).text.target
        (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) r =
      (alloyRlpHeapMultiLib.blockLib k).text.target
        (alloyRlpHeapMultiLib.blockPlacement mpl k) (heapAllocatorReloc r) := by
  have hc := List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hm : heapAllocatorReloc r ∈ (alloyRlpHeapMultiLib.blockLib k).text.relocs := by
    rw [← hc.1.1.1.1.1.2]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  simp only [CodeBlock.target, CodeBlock.resolve, hc.1.1.2 r hr, hc.1.2 _ hm,
    MultiPlacedLib.blockPlacement]
  exact congrArg (fun t => addSignedAddr t r.addend)
    (heapAllocator_sparse_resolve mpl r.sym (hs.2 r hr))

/-- Per-block valid stock placements for every exact-length retained block,
derived from the original reviewed library placement, with no extra address
or linker-range assumptions. -/
theorem heapAllocator_sparse_placeable (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (mallocngLib.blockLib i).text.Placeable
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  have hb := List.all_eq_true.mp heapAllocator_block_bounds (i, k) hik
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  apply heapAllocator_placeable_transport
    (pl := mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i)
    (ql := alloyRlpHeapMultiLib.blockPlacement mpl k)
    (List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik)
    (List.all_eq_true.mp heapAllocator_link_certificates (i, k) hik)
    (heapAllocator_sparse_base mpl i k hs.1)
    (by simp only [MultiPlacedLib.blockPlacement, heapAllocatorSparsePlacement,
        hs.1, Option.getD_some])
    (heapAllocator_sparse_targets mpl i k hik)
  exact (alloyRlpHeapMultiLib.placeable_blockLib (of_decide_eq_true hb).2 hp).text

/-- Memcpy has stricter extracted alignment and a padding word; use its actual
prefix length instead of equating the complete source/destination blocks. -/
theorem heapAllocator_sparse_memcpy_placeable (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    (mallocngLib.blockLib 20).text.Placeable
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) 20) := by
  have hd := (alloyRlpHeapMultiLib.placeable_blockLib (i := 41) (by decide) hp).text
  have ha : (mpl.base 41).toNat % 16 = 0 := hd.base_aligned
  have hn : (mpl.base 41).toNat + 400 ≤ 2^64 := hd.no_wrap
  refine ⟨by decide, ?_, ?_, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · change (mpl.base 41).toNat % 4 = 0
    omega
  · change (mpl.base 41).toNat + 396 ≤ 2^64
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

theorem heapAllocator_sparse_blocks_placeable (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    ∀ i ∈ heapAllocatorStockIndices,
      (mallocngLib.blockLib i).text.Placeable
        (mallocngLib.blockPlacement (heapAllocatorSparsePlacement mpl) i) := by
  intro i hi
  rcases List.mem_append.mp hi with hm | hm
  · obtain ⟨⟨j, k⟩, hjk, he⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    exact heapAllocator_sparse_placeable mpl hp i k hjk
  · have he : i = 20 := by simpa only [List.mem_singleton] using hm
    subst i
    exact heapAllocator_sparse_memcpy_placeable mpl hp

theorem heapAllocator_sparse_index_certificates :
    heapAllocatorStockIndices.all (fun i =>
      (match heapAllocatorIndex i with
       | none => false
       | some k => decide (i < mallocngLib.blocks.length ∧
           k < alloyRlpHeapMultiLib.blocks.length ∧
           (mallocngLib.blockLib i).text.code.length ≤
             (alloyRlpHeapMultiLib.blockLib k).text.code.length)) &&
      heapAllocatorStockIndices.all (fun j =>
        decide (i = j ∨ heapAllocatorIndex i ≠ heapAllocatorIndex j))) = true := by
  decide

/-- Distinct retained blocks remain disjoint even though their new block
indices are not in stock order and memcpy's padding is excluded. -/
theorem heapAllocator_sparse_blocks_disjoint (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (i j : Nat)
    (hi : i ∈ heapAllocatorStockIndices) (hj : j ∈ heapAllocatorStockIndices)
    (hne : i ≠ j) :
    RangesDisjoint ((heapAllocatorSparsePlacement mpl).base i).toNat
      (mallocngLib.blockLib i).text.code.length
      ((heapAllocatorSparsePlacement mpl).base j).toNat
      (mallocngLib.blockLib j).text.code.length := by
  have hc := List.all_eq_true.mp heapAllocator_sparse_index_certificates i hi
  have hd := List.all_eq_true.mp heapAllocator_sparse_index_certificates j hj
  simp only [Bool.and_eq_true] at hc hd
  have hij := List.all_eq_true.mp hc.2 j hj
  simp only [decide_eq_true_eq] at hij
  have hik : ∃ k, heapAllocatorIndex i = some k := by
    cases hk : heapAllocatorIndex i with
    | none => simp [hk] at hc
    | some k => exact ⟨k, rfl⟩
  have hjl : ∃ l, heapAllocatorIndex j = some l := by
    cases hl : heapAllocatorIndex j with
    | none => simp [hl] at hd
    | some l => exact ⟨l, rfl⟩
  obtain ⟨k, hk⟩ := hik
  obtain ⟨l, hl⟩ := hjl
  have hkl : k ≠ l := by
    intro he
    exact (hij.resolve_left hne) (hk.trans (he ▸ hl.symm))
  have hci : i < mallocngLib.blocks.length ∧ k < alloyRlpHeapMultiLib.blocks.length ∧
      (mallocngLib.blockLib i).text.code.length ≤
        (alloyRlpHeapMultiLib.blockLib k).text.code.length := by
    simpa only [hk, decide_eq_true_eq] using hc.1
  have hdj : j < mallocngLib.blocks.length ∧ l < alloyRlpHeapMultiLib.blocks.length ∧
      (mallocngLib.blockLib j).text.code.length ≤
        (alloyRlpHeapMultiLib.blockLib l).text.code.length := by
    simpa only [hl, decide_eq_true_eq] using hd.1
  rw [heapAllocator_sparse_base mpl i k hk, heapAllocator_sparse_base mpl j l hl]
  have hiklen := hci.2.2
  have hjllen := hdj.2.2
  rw [MultiPlacedLib.blockLib_text hci.2.1] at hiklen
  rw [MultiPlacedLib.blockLib_text hdj.2.1] at hjllen
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · have hd := hp.blocks_disjoint k l hci.2.1 hdj.2.1 hlt
    unfold RangesDisjoint at *
    omega
  · have hd := hp.blocks_disjoint l k hdj.2.1 hci.2.1 hgt
    unfold RangesDisjoint at *
    omega

end CaseStudies.AlloyRlp.Proofs
