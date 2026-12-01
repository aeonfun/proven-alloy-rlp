module

public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000

def appendAllocatorIndex (i : Nat) : Nat := if 61 ≤ i then i - 23 else i - 22

/-- Reindex the existing reviewed allocator bundle to the Tier C extraction.
Only its allocator block coordinates change; data addresses and linker flags
are the actual caller placement's coordinates. No Placeable fact is assumed
for the synthetic whole Tier B library. -/
def appendAllocatorHeapPlacement (mpl : MultiPlacement) : MultiPlacement where
  base i := mpl.base (if 41 ≤ i ∧ i ≤ 62 then appendAllocatorIndex i else i)
  ρ := mpl.ρ
  relax i := mpl.relax (if 41 ≤ i ∧ i ≤ 62 then appendAllocatorIndex i else i)
  b2b i := mpl.b2b (if 41 ≤ i ∧ i ≤ 62 then appendAllocatorIndex i else i)
  undefWeak := mpl.undefWeak

def appendAllocatorSymbolCheck (s : String) : Bool :=
  match lookupBlockSym s alloyRlpHeapMultiLib.blocks,
      lookupBlockSym s alloyRlpTierCHeapMultiLib.blocks with
  | none, none => true
  | some (i, off), some (j, off') =>
      decide (41 ≤ i ∧ i ≤ 62 ∧ j = appendAllocatorIndex i ∧ off = off')
  | _, _ => false

def appendAllocatorBlockCheck (k : Nat) : Bool :=
  let src := (alloyRlpHeapMultiLib.blockLib k).text
  let dst := (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex k)).text
  decide (41 ≤ k ∧ k ≤ 62 ∧ src.code = dst.code ∧ src.relocs = dst.relocs ∧
    src.symbols = dst.symbols ∧ src.weakRefs = [] ∧ dst.weakRefs = [] ∧
    ∀ r ∈ src.relocs, lookup r.sym src.symbols = none) &&
  src.relocs.all (fun r => appendAllocatorSymbolCheck r.sym)

/-- Kernel-decided checks over the retained real allocator blocks, including
the padded memcpy block. Unretained stock calloc/memset are not included. -/
theorem appendAllocator_certificates :
    (heapAllocatorBlocks ++ [(20, 41)]).all
      (fun p => appendAllocatorBlockCheck p.2) = true := by decide

theorem appendAllocator_resolve (mpl : MultiPlacement) (s : String)
    (hc : appendAllocatorSymbolCheck s = true) :
    alloyRlpHeapMultiLib.resolve (appendAllocatorHeapPlacement mpl) s =
      alloyRlpTierCHeapMultiLib.resolve mpl s := by
  unfold appendAllocatorSymbolCheck at hc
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
      rcases p with ⟨j, off'⟩
      have he : 41 ≤ i ∧ i ≤ 62 ∧ j = appendAllocatorIndex i ∧ off = off' := by
        simpa only [hs, hd, decide_eq_true_eq] using hc
      simp only [appendAllocatorHeapPlacement, he.1, he.2.1, and_self, ↓reduceIte,
        he.2.2.1, he.2.2.2]

theorem appendAllocator_text_patched {src dst : CodeBlock}
    (hc : src.code = dst.code) (hr : src.relocs = dst.relocs)
    (hs : src.symbols = dst.symbols) (hw : src.weakRefs = dst.weakRefs) (pl : Placement) :
    src.patched pl = dst.patched pl := by
  cases src
  cases dst
  cases hc
  cases hr
  cases hs
  cases hw
  rfl

/-- Exact patched bytes under arbitrary caller addresses and relaxation flags.
The bridge uses the actual symbol tables and does not require an unlinked
whole-library loading premise. -/
theorem appendAllocator_patched (mpl : MultiPlacement) (k : Nat)
    (hc : appendAllocatorBlockCheck k = true) :
    (alloyRlpHeapMultiLib.blockProgram (appendAllocatorHeapPlacement mpl) k).code =
      (alloyRlpTierCHeapMultiLib.blockProgram mpl (appendAllocatorIndex k)).code := by
  simp only [appendAllocatorBlockCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  rcases hc with ⟨⟨hlo, hhi, hcode, hrel, hsym, hsw, hdw, hlocal⟩, hresolve⟩
  change (alloyRlpHeapMultiLib.blockLib k).text.patched
      (alloyRlpHeapMultiLib.blockPlacement (appendAllocatorHeapPlacement mpl) k) =
    (alloyRlpTierCHeapMultiLib.blockLib (appendAllocatorIndex k)).text.patched
      (alloyRlpTierCHeapMultiLib.blockPlacement mpl (appendAllocatorIndex k))
  rw [← appendAllocator_text_patched hcode hrel hsym (hsw.trans hdw.symm)]
  apply heapAllocator_patched_congr
  · simp [MultiPlacedLib.blockPlacement, appendAllocatorHeapPlacement, hlo, hhi]
  · simp [MultiPlacedLib.blockPlacement, appendAllocatorHeapPlacement, hlo, hhi]
  · exact hsw
  · exact hlocal
  · intro r hr
    exact appendAllocator_resolve mpl r.sym (hresolve r hr)

theorem appendAllocator_old_loaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) (k : Nat)
    (hc : appendAllocatorBlockCheck k = true) :
    (alloyRlpHeapMultiLib.blockProgram (appendAllocatorHeapPlacement mpl) k).CodeLoaded m := by
  have hr := hc
  simp only [appendAllocatorBlockCheck, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hlo := hr.1.1
  have hhi := hr.1.2.1
  have hi : appendAllocatorIndex k < alloyRlpTierCHeapMultiLib.blocks.length := by
    change appendAllocatorIndex k < 48
    unfold appendAllocatorIndex
    split <;> omega
  apply (hh (appendAllocatorIndex k) hi).of_base_code
  · simp [MultiPlacedLib.blockProgram, PlacedLib.program, MultiPlacedLib.blockPlacement,
      appendAllocatorHeapPlacement, hlo, hhi]
  · exact appendAllocator_patched mpl k hc

/-- Derive the entire restricted loading fact required by the unchanged
allocator hypothesis from the actual Tier C image. The three absent stock
blocks are neither loaded nor assumed. -/
theorem appendAllocator_stock_loaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) :
    heapStockLoaded (appendAllocatorHeapPlacement mpl) heapAllocatorStockIndices m := by
  intro i hi
  rcases List.mem_append.mp hi with hm | hm
  · obtain ⟨⟨j, k⟩, hjk, he⟩ := List.mem_map.mp hm
    change j = i at he
    subst j
    have hc := List.all_eq_true.mp appendAllocator_certificates (i, k)
      (List.mem_append_left _ hjk)
    have hsrc := appendAllocator_old_loaded hh k hc
    have hki := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hjk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hki
    exact hsrc.of_base_code
      (heapAllocator_sparse_base (appendAllocatorHeapPlacement mpl) i k hki.1)
      (heapAllocator_sparse_patched (appendAllocatorHeapPlacement mpl) i k hjk)
  · have he : i = 20 := by simpa only [List.mem_singleton] using hm
    subst i
    have hc := List.all_eq_true.mp appendAllocator_certificates (20, 41)
      (List.mem_append_right _ (List.mem_singleton_self _))
    apply heapAllocator_codeLoaded_prefix (appendAllocator_old_loaded hh 41 hc)
      (heapAllocator_sparse_base (appendAllocatorHeapPlacement mpl) 20 41 (by decide)) 396
    exact heapAllocator_memcpy_prefix _ _

theorem appendAllocator_heap_addrs (mpl : MultiPlacement) :
    heapMallocngAddrs (appendAllocatorHeapPlacement mpl) = heapMallocngAddrs mpl := rfl

theorem appendAllocator_sparse_addrs (mpl : MultiPlacement) :
    mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) =
      { heapMallocngAddrs mpl with base := mpl.base 20 } := by
  rw [heapAllocator_sparse_addrs, appendAllocator_heap_addrs]
  rfl

/-- Remove the restricted loading conjunct using only the real caller's image.
All normal and abnormal outcomes of the allocator contract are retained. -/
theorem appendAllocator_withStockCL {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok prog entry
      (withStockCL (appendAllocatorHeapPlacement mpl) heapAllocatorStockIndices spec)) :
    subroutine_ok prog entry (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono (withStockCL_to_withCodeLoaded h) ?_
    (fun _ _ _ _ hp => hp)
  intro x R s0 hp
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hp
  change s0.mem ⊨ (spec.pre x s0 ∗
    ⌜heapStockLoaded (appendAllocatorHeapPlacement mpl) heapAllocatorStockIndices s0.mem⌝) ∗ R
  have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
  rw [rotate, satisfies_sepConj_pure] at hp ⊢
  exact ⟨hp.1, appendAllocator_stock_loaded hp.2⟩

end CaseStudies.AlloyRlp.Proofs
