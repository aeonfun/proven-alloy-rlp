module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorPlacement
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-- The single reviewed bundle supplies stock malloc at its actual Tier C
address. Restricted loading is derived from the Tier C image, with no extra
caller hypothesis and with the allocator's OOM outcome unchanged. -/
theorem appendAllocator_malloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok (tchPC0.rebase tchPl0.base (fun _ => none)) (tchMpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (allocatorMallocSpec J Syscall.standard γ A) (tchMpl.base 22))) := by
  dsimp only
  have ht := heapStock_subroutine_ok_of_block
    (P := tchPC0.rebase tchPl0.base (fun _ => none)) (j := 4) (by decide)
    ((hAlloc tchMpl RlpTierCHeapPlaced.placeable).malloc_ok γ)
    (by intro pc; simp only [MultiPlacedLib.externAt?_blockProgram_none]
        exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl
  exact appendAllocator_withStockCL ht

/-- Actual Tier C realloc entry, obtained from the same bundle. All original
ownership, accounting and terminal-OOM clauses are preserved. -/
theorem appendAllocator_realloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok (tchPC0.rebase tchPl0.base (fun _ => none)) (tchMpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (allocatorReallocSpec J Syscall.standard γ A) (tchMpl.base 30))) := by
  dsimp only
  have ht := heapStock_subroutine_ok_of_block
    (P := tchPC0.rebase tchPl0.base (fun _ => none)) (j := 13) (by decide)
    ((hAlloc tchMpl RlpTierCHeapPlaced.placeable).realloc_ok γ)
    (by intro pc; simp only [MultiPlacedLib.externAt?_blockProgram_none]
        exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl
  exact appendAllocator_withStockCL ht

/-- The concrete interface reconciles the nominal address-record base. Every
actual static-data address already agrees, without assuming base invariance
of an arbitrary allocator interface. -/
theorem appendAllocator_env_base_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs mpl)
      tp brkStart b ivs s =
    MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
      tp brkStart b ivs s := by
  rw [appendAllocator_sparse_addrs]
  exact mallocngEnv_base_irrel γ (heapMallocngAddrs mpl) (mpl.base 20) tp brkStart b ivs s

end CaseStudies.AlloyRlp.Proofs
