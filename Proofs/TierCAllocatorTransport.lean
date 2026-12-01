module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport
public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Reindex only the retained Tier B stock blocks into the actual Tier C image.
The placement is supplied to the existing universal allocator premise; it
asserts no loading for the unrelated Tier B Rust code. -/
def tierCAllocatorIndex (k : Nat) : Nat :=
  if k = 61 then 38 else if k = 62 then 39 else k - 22

def tierCAllocatorPlacement (mpl : MultiPlacement) : MultiPlacement where
  base k := mpl.base (tierCAllocatorIndex k)
  ρ s := alloyRlpTierCHeapMultiLib.resolve mpl s
  relax k := mpl.relax (tierCAllocatorIndex k)
  b2b k := mpl.b2b (tierCAllocatorIndex k)
  undefWeak := mpl.undefWeak

def tierCAllocatorBlocks : List (Nat × Nat) :=
  heapAllocatorBlocks.map fun (i, k) => (i, tierCAllocatorIndex k)

def tierCAllocatorSymbolCheck (s : String) : Bool :=
  match lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks,
      lookupBlockSym (heapAllocatorSym s) alloyRlpTierCHeapMultiLib.blocks with
  | none, none => true
  | some (i, off), some (k, off') => decide (tierCAllocatorIndex i = k ∧ off = off')
  | _, _ => false

theorem tierCAllocator_certificates :
    tierCAllocatorBlocks.all (fun p =>
      decide (tierCAllocatorIndex ((heapAllocatorIndex p.1).getD 0) = p.2) &&
      heapAllocatorTextCheck (mallocngLib.blockLib p.1).text
        (alloyRlpTierCHeapMultiLib.blockLib p.2).text &&
      (mallocngLib.blockLib p.1).text.relocs.all
        (fun r => heapAllocatorSymbolCheck r.sym && tierCAllocatorSymbolCheck r.sym)) = true := by
  decide

theorem tierCAllocator_resolve (mpl : MultiPlacement) (s : String)
    (hc : tierCAllocatorSymbolCheck s = true) :
    alloyRlpHeapMultiLib.resolve (tierCAllocatorPlacement mpl) (heapAllocatorSym s) =
      alloyRlpTierCHeapMultiLib.resolve mpl (heapAllocatorSym s) := by
  unfold tierCAllocatorSymbolCheck at hc
  unfold MultiPlacedLib.resolve
  cases hs : lookupBlockSym (heapAllocatorSym s) alloyRlpHeapMultiLib.blocks with
  | none =>
    cases hd : lookupBlockSym (heapAllocatorSym s) alloyRlpTierCHeapMultiLib.blocks with
    | none => simp only [tierCAllocatorPlacement, MultiPlacedLib.resolve, hd]
    | some p => simp [hs, hd] at hc
  | some p =>
    rcases p with ⟨i, off⟩
    cases hd : lookupBlockSym (heapAllocatorSym s) alloyRlpTierCHeapMultiLib.blocks with
    | none => simp [hs, hd] at hc
    | some p =>
      rcases p with ⟨k, off'⟩
      have he : tierCAllocatorIndex i = k ∧ off = off' := by
        simpa only [hs, hd, decide_eq_true_eq] using hc
      simp only [tierCAllocatorPlacement, he.1, he.2]

/-- Every retained allocator block agrees after all relocations, for arbitrary
placements and linker flags. This checks the actual Tier C code templates. -/
theorem tierCAllocator_patched (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ tierCAllocatorBlocks) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) i).code =
      (alloyRlpTierCHeapMultiLib.blockProgram mpl k).code := by
  have hc := List.all_eq_true.mp tierCAllocator_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨hi, ht⟩, hr⟩
  change (mallocngLib.blockLib i).text.patched
      (mallocngLib.blockPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) i) =
    (alloyRlpTierCHeapMultiLib.blockLib k).text.patched
      (alloyRlpTierCHeapMultiLib.blockPlacement mpl k)
  rw [← heapAllocator_patched ht]
  have ht' := ht
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ht'
  apply heapAllocator_patched_congr
  · exact congrArg mpl.base hi
  · exact congrArg mpl.relax hi
  · exact ht'.1.1.1.1.2
  · exact ht'.1.1.2
  · intro r hm
    have hd : heapAllocatorReloc r ∈ (alloyRlpTierCHeapMultiLib.blockLib k).text.relocs := by
      rw [← ht'.1.1.1.1.1.2]
      exact List.mem_map.mpr ⟨r, hm, rfl⟩
    change mallocngLib.resolve (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) r.sym =
      (alloyRlpTierCHeapMultiLib.blockLib k).text.resolve
        (alloyRlpTierCHeapMultiLib.blockPlacement mpl k) (heapAllocatorSym r.sym)
    rw [heapAllocator_sparse_resolve _ _ (hr r hm).1,
      tierCAllocator_resolve _ _ (hr r hm).2]
    have hn : lookup (heapAllocatorSym r.sym)
        (alloyRlpTierCHeapMultiLib.blockLib k).text.symbols = none := ht'.1.2 _ hd
    rw [CodeBlock.resolve, hn]
    rfl

theorem tierCAllocator_base (mpl : MultiPlacement) (i k : Nat)
    (hik : (i, k) ∈ tierCAllocatorBlocks) :
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)).base i = mpl.base k := by
  have hc := List.all_eq_true.mp tierCAllocator_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact congrArg mpl.base hc.1.1

theorem tierCAllocator_bounds :
    tierCAllocatorBlocks.all (fun p => decide (p.2 < alloyRlpTierCHeapMultiLib.blocks.length)) = true := by
  decide

/-- Restricted stock loading follows from the real Tier C loaded image.
The discarded calloc, allzerop and memset blocks are never assumed loaded. -/
theorem tierCAllocator_stockLoaded {mpl : MultiPlacement} {m : Memory}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded mpl m) :
    heapStockLoaded (tierCAllocatorPlacement mpl) heapAllocatorStockIndices m := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨⟨j, old⟩, hj, he⟩ := List.mem_map.mp hi
    change j = i at he
    subst j
    have hik : (i, tierCAllocatorIndex old) ∈ tierCAllocatorBlocks :=
      List.mem_map.mpr ⟨(i, old), hj, rfl⟩
    have hk := of_decide_eq_true (List.all_eq_true.mp tierCAllocator_bounds _ hik)
    exact (hcl _ hk).of_base_code
      (tierCAllocator_base mpl i _ hik) (tierCAllocator_patched mpl i _ hik)
  · have he : i = 20 := by simpa only [List.mem_singleton] using hi
    subst i
    apply heapAllocator_codeLoaded_prefix
      (P := mallocngLib.blockProgram (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) 20)
      (hcl 19 (by decide)) (show _ = mpl.base 19 from rfl) 396
    change ((List.range 99).flatMap fun j =>
        bytesOfWordLE ((mallocngLib.blockLib 20).text.wordAt (4 * j))) =
      ((List.range 100).flatMap fun j =>
        bytesOfWordLE ((alloyRlpTierCHeapMultiLib.blockLib 19).text.wordAt (4 * j))).take 396
    decide

/-- Loading adaptation only: all normal and abnormal allocator outcomes are
retained verbatim while the restricted stock precondition is discharged. -/
theorem tierCAllocator_withStockCL {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok prog entry
      (withStockCL (tierCAllocatorPlacement mpl) heapAllocatorStockIndices spec)) :
    subroutine_ok prog entry (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono (withStockCL_to_withCodeLoaded h) ?_ (fun _ _ _ _ hp => hp)
  intro x R s0 hp
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hp
  change s0.mem ⊨ (spec.pre x s0 ∗
    ⌜heapStockLoaded (tierCAllocatorPlacement mpl) heapAllocatorStockIndices s0.mem⌝) ∗ R
  have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
  rw [rotate, satisfies_sepConj_pure] at hp ⊢
  exact ⟨hp.1, tierCAllocator_stockLoaded hp.2⟩

theorem tierCAllocator_subroutine {mpl : MultiPlacement} (i k : Nat)
    (hik : (i, k) ∈ tierCAllocatorBlocks) {entry : BitVec 64} {α : Type} {spec : Spec α}
    (h : subroutine_ok
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) i)
      entry spec) :
    subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl k) entry spec := by
  exact subroutine_ok_of_same_base_code (tierCAllocator_base mpl i k hik)
    (tierCAllocator_patched mpl i k hik)
    (fun _ => by simp only [MultiPlacedLib.externAt?_blockProgram_none]) rfl h

/-- The same single allocator premise supplies the real Tier C malloc,
realloc and free entries, with their distinct upstream-shaped contracts. -/
theorem tierCAllocator_entries {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (mpl : MultiPlacement) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl))
    (subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl 22) (mpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorMallocSpec J Syscall.standard γ A (mpl.base 22)))) ∧
    (subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl 30) (mpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorReallocSpec J Syscall.standard γ A (mpl.base 30)))) ∧
    (subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl 21) (mpl.base 21)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec J γ A (mpl.base 21)))) := by
  dsimp only
  have h4 := tierCAllocator_subroutine 4 22 (by decide)
    (tierCAllocator_withStockCL ((hAlloc mpl hp).malloc_ok γ))
  have h13 := tierCAllocator_subroutine 13 30 (by decide)
    (tierCAllocator_withStockCL ((hAlloc mpl hp).realloc_ok γ))
  have h3 := tierCAllocator_subroutine 3 21 (by decide)
    (tierCAllocator_withStockCL ((hAlloc mpl hp).free_ok γ))
  exact ⟨h4, h13, h3⟩

theorem tierCAllocator_malloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorMallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)))
          (mpl.base 22))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 22) (by decide)
    (tierCAllocator_entries hAlloc mpl hp γ).1 hno hsvc

theorem tierCAllocator_realloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorReallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)))
          (mpl.base 30))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 30) (by decide)
    (tierCAllocator_entries hAlloc mpl hp γ).2.1 hno hsvc

theorem tierCAllocator_free_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 21)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)))
          (mpl.base 21))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 21) (by decide)
    (tierCAllocator_entries hAlloc mpl hp γ).2.2 hno hsvc

end CaseStudies.AlloyRlp.Proofs
