module

public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

/-- Diagnostic interface transformation: encode the nominal address-record base
in the ghost name. Calls at a fixed record retain this tag. This is not an
allocator hypothesis and is not used by any decoder proof. -/
def baseTaggedIface (J : MallocngIface) : MallocngIface where
  MallocngHeap γ A tp brkStart brk b ivs :=
    ⌜γ % 2^64 = A.base.toNat⌝ ∗ J.MallocngHeap (γ / 2^64) A tp brkStart brk b ivs
  MallocngCore γ A brkStart brk b ivs :=
    ⌜γ % 2^64 = A.base.toNat⌝ ∗ J.MallocngCore (γ / 2^64) A brkStart brk b ivs
  Block γ p n := J.Block (γ / 2^64) p n
  block_noWrap γ p n := J.block_noWrap (γ / 2^64) p n

/-- A fixed matching tag erases from the environment. -/
theorem baseTagged_env (J : MallocngIface) (γ : GhostName) (A : MAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (htag : γ % 2^64 = A.base.toNat) :
    MallocngEnv (baseTaggedIface J) γ A tp brkStart b ivs s =
      MallocngEnv J (γ / 2^64) A tp brkStart b ivs s := by
  simp only [MallocngEnv, baseTaggedIface, htag, pure_true, emp_sepConj]

/-- With another nominal base, the same ghost instance is unavailable. -/
theorem baseTagged_env_false (J : MallocngIface) (γ : GhostName) (A : MAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (htag : γ % 2^64 ≠ A.base.toNat) :
    MallocngEnv (baseTaggedIface J) γ A tp brkStart b ivs s = ⌜False⌝ := by
  simp only [MallocngEnv, baseTaggedIface, htag, pure_false_sepConj, sepConj_pure_false]

/-- Post-call environments also erase a matching fixed tag. -/
theorem baseTagged_postEnv (J : MallocngIface) (γ : GhostName) (A : MAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s0 sf : State) (htag : γ % 2^64 = A.base.toNat) :
    MallocngPostEnv (baseTaggedIface J) γ A tp brkStart b ivs s0 sf =
      MallocngPostEnv J (γ / 2^64) A tp brkStart b ivs s0 sf := by
  simp only [MallocngPostEnv, baseTagged_env J γ A tp brkStart b _ sf htag]

/-- Encoding a base does not change the underlying allocator ghost instance. -/
theorem baseTagged_name (γ : GhostName) (base : BitVec 64) :
    (γ * 2^64 + base.toNat) / 2^64 = γ ∧
      (γ * 2^64 + base.toNat) % 2^64 = base.toNat := by
  have hb : base.toNat < 18446744073709551616 := BitVec.isLt base
  simp [Nat.add_div, Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]
  exact hb

/-- All interface well-formedness laws permit this nominal-base tag. -/
theorem baseTagged_ifaceFacts (J : MallocngIface) (hf : MallocngIfaceFacts J) :
    MallocngIfaceFacts (baseTaggedIface J) where
  init := by
    dsimp only [mallocngInitStmt]
    intro mpl tp brkStart auxvPtr R m htp htp' hbrk hm
    obtain ⟨γ, hγ⟩ := hf.init mpl tp brkStart auxvPtr R m htp htp' hbrk hm
    refine ⟨γ * 2^64 + (mallocngAddrsOfPlacement mpl).base.toNat, ?_⟩
    have hn := baseTagged_name γ (mallocngAddrsOfPlacement mpl).base
    simpa only [baseTaggedIface, hn.1, hn.2, pure_true, emp_sepConj] using hγ
  init_resources := by
    intro A tp brkStart htp htp' hbrk
    apply Entails.trans (hf.init_resources A tp brkStart htp htp' hbrk)
    apply bupd_mono
    apply Entails.sepExists_elim
    intro γ
    apply Entails.sepExists_right (γ * 2^64 + A.base.toNat)
    have hn := baseTagged_name γ A.base
    simp only [baseTaggedIface, hn.1, hn.2, pure_true, emp_sepConj]
    exact Entails.refl _
  heap_split_runtime := by
    intro γ A tp brkStart brk b ivs
    dsimp only [baseTaggedIface]
    rw [hf.heap_split_runtime]
    ac_rfl
  heap_roSplit := by
    intro γ A tp brkStart brk b ivs
    obtain ⟨Ro, Rw, hheap, hdup, hro⟩ := hf.heap_roSplit (γ / 2^64) A tp brkStart brk b ivs
    refine ⟨Ro, ⌜γ % 2^64 = A.base.toNat⌝ ∗ Rw, ?_, hdup, ?_⟩
    · dsimp only [baseTaggedIface]
      rw [hheap]
      ac_rfl
    · intro heap a v hh
      exact hro heap a v (SepProp.holds_pure_sepConj hh).2
  block_noRO := fun γ => hf.block_noRO (γ / 2^64)
  block_nonnull := fun γ => hf.block_nonnull (γ / 2^64)
  block_exclusive := fun γ => hf.block_exclusive (γ / 2^64)
  heap_footprint_bound := by
    intro γ A tp brkStart brk b ivs heap hh
    exact hf.heap_footprint_bound (γ / 2^64) A tp brkStart brk b ivs heap
      (SepProp.holds_pure_sepConj hh).2

/-- A fixed matching tag leaves the whole allocator specification unchanged,
including terminal outcomes. -/
theorem baseTagged_mallocSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    allocatorMallocSpec (baseTaggedIface J) svc γ A =
      allocatorMallocSpec J svc (γ / 2^64) A := by
  unfold allocatorMallocSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

theorem baseTagged_reallocSpec (J : MallocngIface) (svc : State → State) 
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    allocatorReallocSpec (baseTaggedIface J) svc γ A =
      allocatorReallocSpec J svc (γ / 2^64) A := by
  unfold allocatorReallocSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

theorem baseTagged_freeSpec (J : MallocngIface) 
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    allocatorFreeSpec (baseTaggedIface J) γ A =
      allocatorFreeSpec J (γ / 2^64) A := by
  unfold allocatorFreeSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

/-- The reviewed single allocator premise is closed under nominal-base tagging.
No allocator correctness or decoding theorem is inferred from the tag. -/
theorem baseTagged_allocatorContract {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) : AllocatorContract (baseTaggedIface J) mpl where
  malloc_ok γ := by
    by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)).base.toNat
    · simpa only [baseTagged_mallocSpec J Syscall.standard γ _ ht] using hAlloc.malloc_ok (γ / 2^64)
    · apply subroutine_ok_iff.2
      intro x R s0 hp hr hpre hs
      simp [withStockCL, ToBaseSpec.toSpec, allocatorMallocSpec,
        baseTagged_env_false J γ _ _ _ _ _ _ ht,
        pure_false_sepConj, sepConj_pure_false] at hpre
  realloc_ok γ := by
    by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)).base.toNat
    · simpa only [baseTagged_reallocSpec J Syscall.standard γ _ ht] using hAlloc.realloc_ok (γ / 2^64)
    · apply subroutine_ok_iff.2
      intro x R s0 hp hr hpre hs
      simp [withStockCL, ToBaseSpec.toSpec, allocatorReallocSpec,
        baseTagged_env_false J γ _ _ _ _ _ _ ht,
        pure_false_sepConj, sepConj_pure_false] at hpre
  free_ok γ := by
    by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)).base.toNat
    · simpa only [baseTagged_freeSpec J γ _ ht] using hAlloc.free_ok (γ / 2^64)
    · apply subroutine_ok_iff.2
      intro x R s0 hp hr hpre hs
      simp [withStockCL, ToBaseSpec.toSpec, allocatorFreeSpec,
        baseTagged_env_false J γ _ _ _ _ _ _ ht,
        pure_false_sepConj, sepConj_pure_false] at hpre

theorem baseTagged_CallocSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    mallocngCallocSpec (baseTaggedIface J) svc γ A =
      mallocngCallocSpec J svc (γ / 2^64) A := by
  unfold mallocngCallocSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

theorem baseTagged_AlignedAllocSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    mallocngAlignedAllocSpec (baseTaggedIface J) svc γ A =
      mallocngAlignedAllocSpec J svc (γ / 2^64) A := by
  unfold mallocngAlignedAllocSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

theorem baseTagged_PosixMemalignSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : MAddrs) (htag : γ % 2^64 = A.base.toNat) :
    mallocngPosixMemalignSpec (baseTaggedIface J) svc γ A =
      mallocngPosixMemalignSpec J svc (γ / 2^64) A := by
  unfold mallocngPosixMemalignSpec
  simp only [baseTagged_env J γ A _ _ _ _ _ htag,
    baseTagged_postEnv J γ A _ _ _ _ _ _ htag]
  rfl

/-- The full reviewed upstream interface bundle also permits the tag. In
particular, neither its initialization laws nor its entry contracts force
nominal-base irrelevance at a fixed ghost name. -/
theorem baseTagged_topFacts (J : MallocngIface) (hf : MallocngTopFacts J) :
    MallocngTopFacts (baseTaggedIface J) where
  toMallocngIfaceFacts := baseTagged_ifaceFacts J hf.toMallocngIfaceFacts
  entries_ok := by
    intro mpl svc hp hs
    have he := hf.entries_ok mpl svc hp hs
    constructor
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.malloc_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [← allocatorMallocSpec_upstream, baseTagged_mallocSpec J svc γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngMallocSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.free_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [← allocatorFreeSpec_upstream, baseTagged_freeSpec J γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngFreeSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.calloc_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [baseTagged_CallocSpec J svc γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngCallocSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.realloc_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [← allocatorReallocSpec_upstream, baseTagged_reallocSpec J svc γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngReallocSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.alignedAlloc_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [baseTagged_AlignedAllocSpec J svc γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngAlignedAllocSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre
    · intro γ
      obtain ⟨hexp, i, off, hlk, hsub⟩ := he.posixMemalign_ok (γ / 2^64)
      refine ⟨hexp, i, off, hlk, ?_⟩
      by_cases ht : γ % 2^64 = (mallocngAddrsOfPlacement mpl).base.toNat
      · simpa only [baseTagged_PosixMemalignSpec J svc γ _ ht] using hsub
      · apply subroutine_ok_iff.2
        intro x R s0 hpc hrun hpre hsp
        simp [MultiPlacedLib.withCodeLoaded, ToBaseSpec.toSpec, mallocngPosixMemalignSpec,
          baseTagged_env_false J γ _ _ _ _ _ _ ht,
          pure_false_sepConj, sepConj_pure_false] at hpre

/-- At a legal heap placement, the tagged reviewed environment is the original
one, whereas the tagged sparse environment is false. Thus a universal equality
bridge would force the reviewed environment itself to be uninhabited. This
statement does not claim that the unrestricted decoder theorem is false. -/
theorem baseTagged_heap_bridge_iff_false (J : MallocngIface) (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) :
    let taggedName := γ * 2^64 + (heapMallocngAddrs mpl).base.toNat
    (MallocngEnv (baseTaggedIface J) taggedName (heapMallocngAddrs mpl)
        tp brkStart b ivs s =
      MallocngEnv (baseTaggedIface J) taggedName
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s) ↔
    MallocngEnv J γ (heapMallocngAddrs mpl) tp brkStart b ivs s = ⌜False⌝ := by
  dsimp only
  have hn := baseTagged_name γ (heapMallocngAddrs mpl).base
  have hne : (heapMallocngAddrs mpl).base.toNat ≠
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)).base.toNat := by
    intro heq
    have hb : mpl.base 0 = mpl.base 42 := BitVec.eq_of_toNat_eq heq
    apply heapAllocator_reviewed_sparse_addrs_ne mpl hp
    rw [heapAllocator_sparse_addrs, ← hb]
    rfl
  rw [baseTagged_env J _ _ tp brkStart b ivs s hn.2, hn.1]
  rw [baseTagged_env_false J _ _ tp brkStart b ivs s (by rw [hn.2]; exact hne)]

/-- More directly, no forward entailment exists for the tagged interface when
the original reviewed environment is satisfiable. Both allocator bundles are
preserved by the transformation above. No global satisfiability assertion or
counterexample machine execution is assumed or claimed here. -/
theorem baseTagged_heap_no_forward_bridge (J : MallocngIface) (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (R : SepProp)
    (hm : s.mem ⊨ MallocngEnv J γ (heapMallocngAddrs mpl) tp brkStart b ivs s ∗ R) :
    let taggedName := γ * 2^64 + (heapMallocngAddrs mpl).base.toNat
    ¬ (MallocngEnv (baseTaggedIface J) taggedName (heapMallocngAddrs mpl)
        tp brkStart b ivs s ⊢
      MallocngEnv (baseTaggedIface J) taggedName
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s) := by
  dsimp only
  intro hbridge
  have hn := baseTagged_name γ (heapMallocngAddrs mpl).base
  have hne : (heapMallocngAddrs mpl).base.toNat ≠
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)).base.toNat := by
    intro heq
    have hb : mpl.base 0 = mpl.base 42 := BitVec.eq_of_toNat_eq heq
    apply heapAllocator_reviewed_sparse_addrs_ne mpl hp
    rw [heapAllocator_sparse_addrs, ← hb]
    rfl
  rw [baseTagged_env J _ _ tp brkStart b ivs s hn.2, hn.1,
    baseTagged_env_false J _ _ tp brkStart b ivs s (by rw [hn.2]; exact hne)] at hbridge
  exact not_satisfies_false_sepConj (Satisfies.mono (sepConj_mono_left hbridge) hm)

/-- Conditional countermodel to the proposed same-ghost bridge: from any
satisfiable reviewed environment and the existing two bundles, construct an
interface satisfying both bundles whose reviewed environment is satisfiable
but does not entail its sparse environment at the same ghost instance.

This isolates an invalid proposed proof rule. It is not a new premise, not a
change to AllocatorContract, and not a machine counterexample to decoding. -/
theorem heapAllocator_sameGhost_bridge_obstruction (J : MallocngIface)
    (hFacts : MallocngTopFacts J) (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (hAlloc : AllocatorContract J mpl)
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) (R : SepProp)
    (hm : s.mem ⊨ MallocngEnv J γ (heapMallocngAddrs mpl) tp brkStart b ivs s ∗ R) :
    ∃ (K : MallocngIface) (name : GhostName),
      MallocngTopFacts K ∧ AllocatorContract K mpl ∧
      (s.mem ⊨ MallocngEnv K name (heapMallocngAddrs mpl) tp brkStart b ivs s ∗ R) ∧
      ¬ (MallocngEnv K name (heapMallocngAddrs mpl) tp brkStart b ivs s ⊢
        MallocngEnv K name (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))
          tp brkStart b ivs s) := by
  refine ⟨baseTaggedIface J, γ * 2^64 + (heapMallocngAddrs mpl).base.toNat,
    baseTagged_topFacts J hFacts, baseTagged_allocatorContract hAlloc, ?_,
    baseTagged_heap_no_forward_bridge J mpl hp γ tp brkStart b ivs s R hm⟩
  have hn := baseTagged_name γ (heapMallocngAddrs mpl).base
  rw [baseTagged_env J _ _ tp brkStart b ivs s hn.2, hn.1]
  exact hm

end CaseStudies.AlloyRlp.Proofs
