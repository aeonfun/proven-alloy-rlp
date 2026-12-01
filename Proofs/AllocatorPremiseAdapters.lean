module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryFree
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorCarried
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs AllocatorEntry

/-- Transport restricted entry loading between two views of the same retained
stock programs. This requires every retained block, not just the public entry. -/
theorem stock_entry_of_agreement {p q : MultiPlacement} {i : Nat}
    (hi : i ∈ heapAllocatorStockIndices)
    (hb : ∀ j ∈ heapAllocatorStockIndices,
      (heapAllocatorSparsePlacement p).base j = (heapAllocatorSparsePlacement q).base j)
    (hc : ∀ j ∈ heapAllocatorStockIndices,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement p) j).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement q) j).code)
    {α : Type} {entry : BitVec 64} {spec : Spec α}
    (h : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement p) i) entry
      (withStockCL p heapAllocatorStockIndices spec)) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement q) i) entry
      (withStockCL q heapAllocatorStockIndices spec) := by
  have hl : heapStockLoaded p heapAllocatorStockIndices =
      heapStockLoaded q heapAllocatorStockIndices := by
    funext m
    apply propext
    constructor
    · intro h j hj
      exact (h j hj).of_base_code (hb j hj).symm (hc j hj).symm
    · intro h j hj
      exact (h j hj).of_base_code (hb j hj) (hc j hj)
  have hw : withStockCL p heapAllocatorStockIndices spec =
      withStockCL q heapAllocatorStockIndices spec := by
    unfold withStockCL
    rw [hl]
  rw [hw] at h
  exact subroutine_ok_of_same_base_code (hb i hi) (hc i hi)
    (fun _ => by simp only [MultiPlacedLib.externAt?_blockProgram_none]) rfl h

/-- Retained stock base coordinates of the raw and append adapters agree. -/
theorem raw_append_stock_base (mpl : MultiPlacement) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) :
    (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base i =
      (heapAllocatorSparsePlacement (Raw.rawAllocatorHeapPlacement mpl)).base i := by
  have h : (List.range 24).all (fun j => decide
      ((if 41 ≤ (heapAllocatorIndex j).getD 0 ∧ (heapAllocatorIndex j).getD 0 ≤ 62
        then appendAllocatorIndex ((heapAllocatorIndex j).getD 0)
        else (heapAllocatorIndex j).getD 0) =
        Raw.rawAllocatorHeapIndex ((heapAllocatorIndex j).getD 0))) = true := by decide
  exact congrArg mpl.base (of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_range.mpr (stockIndex_lt hi))))

/-- Retained stock base coordinates of the word/nested and append adapters agree. -/
theorem tierC_append_stock_base (mpl : MultiPlacement) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) :
    (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base i =
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)).base i := by
  have h : (List.range 24).all (fun j => decide
      ((if 41 ≤ (heapAllocatorIndex j).getD 0 ∧ (heapAllocatorIndex j).getD 0 ≤ 62
        then appendAllocatorIndex ((heapAllocatorIndex j).getD 0)
        else (heapAllocatorIndex j).getD 0) =
        tierCAllocatorIndex ((heapAllocatorIndex j).getD 0))) = true := by decide
  exact congrArg mpl.base (of_decide_eq_true
    (List.all_eq_true.mp h i (List.mem_range.mpr (stockIndex_lt hi))))

theorem append_stock_code (mpl : MultiPlacement) (i k : Nat)
    (hik : (i,k) ∈ heapAllocatorBlocks) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).code =
      (alloyRlpTierCHeapMultiLib.blockProgram mpl (appendAllocatorIndex k)).code := by
  exact (heapAllocator_sparse_patched _ i k hik).trans
    (appendAllocator_patched mpl k
      (List.all_eq_true.mp appendAllocator_certificates (i,k) (List.mem_append_left _ hik)))

theorem raw_append_stock_code (mpl : MultiPlacement) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement (Raw.rawAllocatorHeapPlacement mpl)) i).code := by
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨⟨j,k⟩, hjk, he⟩ := List.mem_map.mp hi
    change j = i at he
    subst j
    have hcert : heapAllocatorBlocks.all (fun p => decide
        ((p.2, appendAllocatorIndex p.2) ∈ Raw.rawAllocatorHeapBlocks)) = true := by decide
    have hpair := of_decide_eq_true (List.all_eq_true.mp hcert (i,k) hjk)
    exact (append_stock_code mpl i k hjk).trans
      ((heapAllocator_sparse_patched _ i k hjk).trans (Raw.raw_allocator_patched mpl k _ hpair)).symm
  · have he : i = 20 := by simpa using hi
    subst i
    rfl

theorem tierC_append_stock_code (mpl : MultiPlacement) (i : Nat)
    (hi : i ∈ heapAllocatorStockIndices) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) i).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) i).code := by
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨⟨j,k⟩, hjk, he⟩ := List.mem_map.mp hi
    change j = i at he
    subst j
    have hcert : heapAllocatorBlocks.all (fun p => decide
        (tierCAllocatorIndex p.2 = appendAllocatorIndex p.2)) = true := by decide
    have heq := of_decide_eq_true (List.all_eq_true.mp hcert (i,k) hjk)
    have hpair : (i, tierCAllocatorIndex k) ∈ tierCAllocatorBlocks :=
      List.mem_map.mpr ⟨(i,k), hjk, rfl⟩
    rw [append_stock_code mpl i k hjk, tierCAllocator_patched mpl i _ hpair, heq]
  · have he : i = 20 := by simpa using hi
    subst i
    rfl

/-- Identical retained programs and address records transport all three unchanged clauses. -/
theorem allocatorContract_of_stock_agreement {J : MallocngIface} {p q : MultiPlacement}
    (hb : ∀ j ∈ heapAllocatorStockIndices,
      (heapAllocatorSparsePlacement p).base j = (heapAllocatorSparsePlacement q).base j)
    (hc : ∀ j ∈ heapAllocatorStockIndices,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement p) j).code =
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement q) j).code)
    (ha : mallocngAddrsOfPlacement (heapAllocatorSparsePlacement p) =
      mallocngAddrsOfPlacement (heapAllocatorSparsePlacement q))
    (h : AllocatorContract J p) : AllocatorContract J q where
  malloc_ok γ := by
    have ht := stock_entry_of_agreement (i := 4) (by decide) hb hc (h.malloc_ok γ)
    rw [ha, hb 4 (by decide)] at ht
    exact ht
  realloc_ok γ := by
    have ht := stock_entry_of_agreement (i := 13) (by decide) hb hc (h.realloc_ok γ)
    rw [ha, hb 13 (by decide)] at ht
    exact ht
  free_ok γ := by
    have ht := stock_entry_of_agreement (i := 3) (by decide) hb hc (h.free_ok γ)
    rw [ha, hb 3 (by decide)] at ht
    exact ht

/-- The public Spec adapter supplies the internal append view without any extra assumption. -/
theorem allocatorContract_raw_to_append {J : MallocngIface} (mpl : MultiPlacement)
    (h : AllocatorContract J (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)) :
    AllocatorContract J (appendAllocatorHeapPlacement mpl) := by
  exact allocatorContract_of_stock_agreement
    (fun i hi => (raw_append_stock_base mpl i hi).symm)
    (fun i hi => (raw_append_stock_code mpl i hi).symm)
    ((Raw.raw_allocator_addrs mpl).trans (appendAllocator_sparse_addrs mpl).symm) h

/-- The same public Spec adapter supplies the internal word/nested view. -/
theorem allocatorContract_raw_to_tierC {J : MallocngIface} (mpl : MultiPlacement)
    (h : AllocatorContract J (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)) :
    AllocatorContract J (tierCAllocatorPlacement mpl) := by
  exact allocatorContract_of_stock_agreement
    (tierC_append_stock_base mpl) (tierC_append_stock_code mpl)
    ((appendAllocator_sparse_addrs mpl).trans (tierCAllocator_addrs mpl).symm)
    (allocatorContract_raw_to_append mpl h)

end CaseStudies.AlloyRlp.Proofs
