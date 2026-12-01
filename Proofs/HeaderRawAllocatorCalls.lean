module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorPlacement
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-- Stock loading is proved from Tier C loading inside the transport. The
allocator's normal and abnormal outcomes are retained verbatim. -/
theorem raw_withStockCL {α : Type} {P : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok P entry
      (withStockCL (rawAllocatorHeapPlacement mpl) heapAllocatorStockIndices spec)) :
    subroutine_ok P entry (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono (withStockCL_to_withCodeLoaded h) ?_
    (fun _ _ _ _ hp => hp)
  intro x R s0 hp
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hp
  change s0.mem ⊨ (spec.pre x s0 ∗
    ⌜heapStockLoaded (rawAllocatorHeapPlacement mpl) heapAllocatorStockIndices s0.mem⌝) ∗ R
  have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
  rw [rotate, satisfies_sepConj_pure] at hp ⊢
  exact ⟨hp.1, raw_allocator_stock_loaded hp.2⟩

/-- Byte-identical, hook-free stock-to-Tier-C program transport. -/
theorem raw_allocator_stock_subroutine {mpl : MultiPlacement}
    (i j k : Nat) (hij : (i,j) ∈ heapAllocatorBlocks) (hjk : (j,k) ∈ rawAllocatorHeapBlocks)
    {entry : BitVec 64} {α : Type} {spec : Spec α}
    (h : subroutine_ok (mallocngLib.blockProgram
      (heapAllocatorSparsePlacement (rawAllocatorHeapPlacement mpl)) i) entry spec) :
    subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl k) entry spec := by
  have old := heapAllocator_sparse_subroutine_ok i j hij h
  refine subroutine_ok_of_same_base_code
    (Q := alloyRlpHeapMultiLib.blockProgram (rawAllocatorHeapPlacement mpl) j)
    (P := alloyRlpTierCHeapMultiLib.blockProgram mpl k)
    (raw_allocator_heap_base mpl j k hjk) (raw_allocator_patched mpl j k hjk) ?_ rfl old
  intro pc
  simp only [MultiPlacedLib.externAt?_blockProgram_none]

abbrev rawAllocatorAddrs (mpl : MultiPlacement) :=
  mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (rawAllocatorHeapPlacement mpl))

/-- The sole placement-indexed allocator premise supplies the actual Tier C
malloc entry at block 22. No Rust block is included in the premise. -/
theorem raw_allocator_malloc (J : MallocngIface) (mpl : MultiPlacement)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl 22) (mpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorMallocSpec J Syscall.standard γ (rawAllocatorAddrs mpl) (mpl.base 22))) := by
  have h := raw_allocator_stock_subroutine 4 44 22 (by decide) (by decide)
    (raw_withStockCL ((hAlloc mpl hp).malloc_ok γ))
  exact h

/-- The corresponding real Tier C free entry, with unchanged ownership,
accounting and abnormal-outcome clauses. -/
theorem raw_allocator_free (J : MallocngIface) (mpl : MultiPlacement)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram mpl 21) (mpl.base 21)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec J γ (rawAllocatorAddrs mpl) (mpl.base 21))) := by
  have h := raw_allocator_stock_subroutine 3 43 21 (by decide) (by decide)
    (raw_withStockCL ((hAlloc mpl hp).free_ok γ))
  exact h

/-- The adapted allocator sees precisely the reviewed static addresses;
only its nominal heap base is the retained errno block. -/
theorem raw_allocator_addrs (mpl : MultiPlacement) :
    rawAllocatorAddrs mpl = { heapMallocngAddrs mpl with base := mpl.base 20 } := by
  rw [rawAllocatorAddrs, heapAllocator_sparse_addrs]
  rfl

/-- The concrete real interface is nominal-base insensitive, as in the
Vec<u8> template. This is proved, not assumed for arbitrary interfaces. -/
theorem raw_allocator_env (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (heapMallocngAddrs mpl) tp brkStart b ivs s =
      MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (rawAllocatorAddrs mpl) tp brkStart b ivs s := by
  rw [raw_allocator_addrs]
  exact mallocngEnv_base_irrel γ (heapMallocngAddrs mpl) (mpl.base 20) tp brkStart b ivs s

theorem raw_allocator_postEnv (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (heapMallocngAddrs mpl) tp brkStart b ivs s0 sf =
      MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (rawAllocatorAddrs mpl) tp brkStart b ivs s0 sf := by
  simp only [MallocngPostEnv, raw_allocator_env]

end CaseStudies.AlloyRlp.Proofs.Raw
