module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import VerifiedLibraries.Mallocng.Proofs.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The reviewed allocator contract at the decoder's own cutpoints

`HeapAllocatorTransport` reduces the extracted-block obligation to the sparse stock blocks and
`HeapAllocatorBaseMatch` shows the sparse and reviewed address records describe the same heap
environment. This module puts those two facts together with `heapPC44/52/43_rebase_eq`, so the
single premise `hAlloc : AllocatorContract` yields the three entry contracts in exactly the shape
the decoder's growth and cleanup cutpoints need:

* the program is the **rebased extracted block** (`heapPC52.rebase heapPl52.base (fun _ => none)`),
  not the multi-library block program, so `SepWP` cutpoints in block 12, 65 and 66 can hand over to
  it directly;
* the specification is stated at `heapMallocngAddrs mpl`, the reviewed address record that
  `heapCallSpec` itself uses, so no address translation is left to the caller;
* the allocation size ceiling is `allocatorReallocSpec`/`allocatorMallocSpec`'s own, unchanged.

Nothing about allocator behaviour is assumed beyond `hAlloc`. In particular the three lemmas below
show that the *reviewed* postconditions already carry the three things the decoder side needs and
which had previously only been stated as the predicates `heapU8MallocCallee` /
`heapU8ReallocCallee` / `heapU8FreeCallee`: a non-null returned pointer whenever the request is
within the allocator's ceiling, the restored `sp`/`lr` and callee-saved registers, and the
non-allocator process state. -/

/-! ### The address record is a specification parameter, not part of the contract

`allocatorMallocSpec` and friends take the `MallocngAddrs` record as an ordinary parameter, and the
only clauses that mention it are the environment pre/postconditions. So when the two records give
the same `MallocngEnv` at every state, the whole specifications agree. `heapAllocator_env_base_match`
supplies exactly that at the concrete `VerifiedLibraries.Mallocng.Proofs.mallocngIface` witness. -/

/-- Two address records that induce the same environment at every state, budget and interval list
give the same `malloc` specification. -/
theorem allocatorMallocSpec_env_eq {J : MallocngIface} {svc : State → State} {γ : GhostName}
    {A A' : MAddrs}
    (h : ∀ (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)) (s : State),
      MallocngEnv J γ A tp brkStart b ivs s = MallocngEnv J γ A' tp brkStart b ivs s)
    (base : BitVec 64) :
    allocatorMallocSpec J svc γ A base = allocatorMallocSpec J svc γ A' base := by
  simp only [allocatorMallocSpec, MallocngPostEnv, h]

/-- The same for `realloc`, whose environment clause is the only place the record appears. -/
theorem allocatorReallocSpec_env_eq {J : MallocngIface} {svc : State → State} {γ : GhostName}
    {A A' : MAddrs}
    (h : ∀ (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)) (s : State),
      MallocngEnv J γ A tp brkStart b ivs s = MallocngEnv J γ A' tp brkStart b ivs s)
    (base : BitVec 64) :
    allocatorReallocSpec J svc γ A base = allocatorReallocSpec J svc γ A' base := by
  simp only [allocatorReallocSpec, MallocngPostEnv, h]

/-- The same for `free`. -/
theorem allocatorFreeSpec_env_eq {J : MallocngIface} {γ : GhostName} {A A' : MAddrs}
    (h : ∀ (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)) (s : State),
      MallocngEnv J γ A tp brkStart b ivs s = MallocngEnv J γ A' tp brkStart b ivs s)
    (base : BitVec 64) :
    allocatorFreeSpec J γ A base = allocatorFreeSpec J γ A' base := by
  simp only [allocatorFreeSpec, MallocngPostEnv, h]

/-- The reviewed record and the sparse stock record give the same three specifications. This turns
`hAlloc`, which is stated at the sparse record, into a statement at the record `heapCallSpec` uses. -/
theorem heapAllocatorSpecs_env_reviewed (mpl : MultiPlacement) (γ : GhostName) (base : BitVec 64) :
    allocatorMallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ (heapMallocngAddrs mpl) base =
      allocatorMallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base ∧
    allocatorReallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ (heapMallocngAddrs mpl) base =
      allocatorReallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base ∧
    allocatorFreeSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs mpl) base =
      allocatorFreeSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base := by
  have henv : ∀ (tp brkStart : BitVec 64) (b : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)) (s : State),
      MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s =
        MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s :=
    fun tp brkStart b ivs s => heapAllocator_env_base_match mpl γ tp brkStart b ivs s
  exact ⟨allocatorMallocSpec_env_eq henv base,
    allocatorReallocSpec_env_eq henv base,
    allocatorFreeSpec_env_eq henv base⟩

/-! ### The three extracted entry contracts, at the rebased blocks, with reviewed specs

`heapExtractedAllocatorContract_of_allocatorContract` already gives the three `subroutine_ok`s over
the multi-library block programs at the sparse record. Two rewrites turn each into the form a
decoder cutpoint consumes: the block program is definitionally the rebased `heapPCN`, and the
specification is the reviewed-record one by `heapAllocatorSpecs_env_reviewed`.

The concrete interface is fixed to `mallocngIface`, the witness `MallocngTopFacts` supplies, because
that is the interface `heapCallSpec` and `heapAllocator_env_base_match` are stated for. This is not a
restriction of the allocator premise: it is the same interface the reviewed contracts use. -/

/-- The `realloc` specification at the reviewed record equals the one at the sparse stock record.
`hAlloc` is stated at the sparse record, so this is the rewrite that puts it in the form
`heapCallSpec` and the decoder cutpoints use. -/
theorem heapAllocatorReallocSpec_reviewed (mpl : MultiPlacement) (γ : GhostName)
    (base : BitVec 64) :
    allocatorReallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (heapMallocngAddrs mpl) base =
      allocatorReallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base :=
  (heapAllocatorSpecs_env_reviewed mpl γ base).2.1

/-- The same for `malloc`. -/
theorem heapAllocatorMallocSpec_reviewed (mpl : MultiPlacement) (γ : GhostName)
    (base : BitVec 64) :
    allocatorMallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (heapMallocngAddrs mpl) base =
      allocatorMallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base :=
  (heapAllocatorSpecs_env_reviewed mpl γ base).1

/-- The same for `free`. -/
theorem heapAllocatorFreeSpec_reviewed (mpl : MultiPlacement) (γ : GhostName)
    (base : BitVec 64) :
    allocatorFreeSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (heapMallocngAddrs mpl) base =
      allocatorFreeSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) base :=
  (heapAllocatorSpecs_env_reviewed mpl γ base).2.2

/-- **The `realloc` entry contract the growth path calls.** One premise
`hAlloc : AllocatorContract mallocngIface heapMpl` yields `subroutine_ok` for the rebased extracted
block 52 at its own base, with the *unchanged* reviewed `allocatorReallocSpec` stated at
`heapMallocngAddrs heapMpl` — the record `heapCallSpec` itself uses.

The program and entry are the extracted block 52 and `heapPl52.base`, which are definitionally
`alloyRlpHeapMultiLib.blockProgram heapMpl 52` and `heapMpl.base 52`; the specification is the
sparse-record one rewritten by `heapAllocatorReallocSpec_reviewed`. So this is the transport
reduction applied to the one named allocator premise, with no extra fact. -/
theorem heapU8Allocator_realloc_ok [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (γ : GhostName) :
    subroutine_ok (heapPC52.rebase heapPl52.base (fun _ => none)) heapPl52.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (allocatorReallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (heapMallocngAddrs heapMpl) heapPl52.base)) := by
  have h := (heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).2.1
  simp only [ToBaseSpec.toSpec] at h
  rw [← heapAllocatorReallocSpec_reviewed] at h
  rw [← heapPC52_rebase_eq] at h
  exact h

/-- The `malloc` entry contract, for the first-allocation branch of `grow_one`. -/
theorem heapU8Allocator_malloc_ok [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (γ : GhostName) :
    subroutine_ok (heapPC44.rebase heapPl44.base (fun _ => none)) heapPl44.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (allocatorMallocSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface Syscall.standard γ
          (heapMallocngAddrs heapMpl) heapPl44.base)) := by
  have h := (heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).1
  simp only [ToBaseSpec.toSpec] at h
  rw [← heapAllocatorMallocSpec_reviewed] at h
  rw [← heapPC44_rebase_eq] at h
  exact h

/-- The `free` entry contract, for the decoder's error-cleanup path. -/
theorem heapU8Allocator_free_ok [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (γ : GhostName) :
    subroutine_ok (heapPC43.rebase heapPl43.base (fun _ => none)) heapPl43.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (allocatorFreeSpec VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
          (heapMallocngAddrs heapMpl) heapPl43.base)) := by
  have h := (heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).2.2
  simp only [ToBaseSpec.toSpec] at h
  rw [← heapAllocatorFreeSpec_reviewed] at h
  rw [← heapPC43_rebase_eq] at h
  exact h

end CaseStudies.AlloyRlp.Proofs
