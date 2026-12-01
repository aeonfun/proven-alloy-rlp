module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes
public import VerifiedLibraries.Mallocng.Proofs.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Local alias for `MallocngAddrs`: `ProofLib` exports a distinct type of that name, so an
unqualified occurrence is ambiguous in this namespace. Every occurrence below uses this alias. -/
abbrev MAddrs := VerifiedLibraries.Mallocng.MallocngAddrs

/-! ## Concrete-interface nominal-base irrelevance

The reviewed contract's environment is stated at `heapMallocngAddrs mpl`, whose `base` is
`mpl.base 0`. The sparse stock view that `HeapAllocatorSparse` builds resolves the same symbols but
sets `base := mpl.base 42` (the extracted `__errno_location` block). `HeapAllocatorSparse` records
that gap explicitly and says it does *not* assume base-insensitivity of an arbitrary allocator
interface.

For the concrete invariant, `base` is a dead field:

* `MallocngWFInflight`'s only mention is `base_wf : True`;
* every other `base` occurrence in that structure is a `MetaAreaDesc.base` field projection from
  `st.metaAreas`, not the parameter;
* `MallocngCoreStInflightA` feeds it `A.base` and mentions no other part of `A` that depends on it;
* `MallocngRuntime A tp` and `MallocngRoTablesA A` read `tp`, the tables, the ctx, the lock and the
  libc pointer, never `base`.

So the environment is genuinely insensitive to `A.base` for the *concrete* `mallocngIface`
witness. The two records are interchangeable for that witness.

This is a fact about `mallocngIface`'s own definitions, not a claim that an arbitrary
`MallocngIface` is base-insensitive: `MallocngIface.MallocngHeap` is an abstract field, so nothing
here says anything about a different interface. The historical `StaleDecodeVecU8Correct` target (now in
`Testing/StaleTierBTargets.lean`) quantified over arbitrary `h.iface` with
`MallocngTopFacts h.iface`. Concrete base irrelevance did not establish that
unrestricted target. The current public target fixes `mallocngIface`. -/

/-- The machine-level heap invariant does not depend on its nominal `base` argument. -/
theorem mallocngWFInflight_base_irrel (inflight : Nat) (base base' brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) :
    MallocngWFInflight inflight base brkStart brk liveCost peakCost st →
      MallocngWFInflight inflight base' brkStart brk liveCost peakCost st :=
  fun h => { h with base_wf := trivial }

/-- `MallocngCoreStA` sees only `A.base` through the invariant above, so it too is insensitive to
which nominal base the address record carries. -/
theorem mallocngCoreStInflightA_base_irrel (inflight : Nat) (γ : GhostName)
    (A : MAddrs) (base' : BitVec 64) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      MallocngCoreStInflightA inflight γ { A with base := base' } brkStart brk
        liveCost peakCost st := by
  unfold MallocngCoreStInflightA
  rw [show (⌜MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st⌝ : SepProp) =
      ⌜MallocngWFInflight inflight base' brkStart brk liveCost peakCost st⌝ from by
    congr 1
    exact propext ⟨mallocngWFInflight_base_irrel _ _ _ _ _ _ _ _,
      mallocngWFInflight_base_irrel _ _ _ _ _ _ _ _⟩]

/-- **The reviewed witness's heap assertion ignores `base`, at the heap level.**

`mallocngEnv_base_irrel` proves this for the whole `MallocngEnv`; the environment bundles a pure
`tpidrEl0`/`brkStart` conjunct that does not involve the address record, so the substantive content is
this statement about `mallocngIface.MallocngHeap` alone. Stating it separately is what lets a
consumer that only holds a heap assertion — not a whole environment — swap the record. -/
theorem mallocngHeap_base_irrel (γ : GhostName) (A : MAddrs) (base' : BitVec 64)
    (tp brkStart brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    mallocngIface.MallocngHeap γ A tp brkStart brk b ivs =
      (mallocngIface.MallocngHeap γ { A with base := base' } tp brkStart brk b ivs : SepProp) := by
  simp only [mallocngIface]
  rw [MallocngHeapImpl_eq, MallocngHeapImpl_eq]
  rw [MallocngCoreImpl_eq, MallocngCoreImpl_eq]
  have hcore : (∃∗ st : MallocngSt, ⌜MallocngCountIvsWF b ivs st⌝ ∗
      MallocngCoreStInflightA 0 γ A brkStart brk b.liveCost b.peakCost st) =
      (∃∗ st : MallocngSt, ⌜MallocngCountIvsWF b ivs st⌝ ∗
        MallocngCoreStInflightA 0 γ { A with base := base' } brkStart brk b.liveCost
          b.peakCost st) := by
    have hfun : (fun st : MallocngSt => ⌜MallocngCountIvsWF b ivs st⌝ ∗
        MallocngCoreStInflightA 0 γ A brkStart brk b.liveCost b.peakCost st) =
        (fun st : MallocngSt => ⌜MallocngCountIvsWF b ivs st⌝ ∗
          MallocngCoreStInflightA 0 γ { A with base := base' } brkStart brk b.liveCost
            b.peakCost st) := by
      funext st
      exact congrArg (fun Q => ⌜MallocngCountIvsWF b ivs st⌝ ∗ Q)
        (mallocngCoreStInflightA_base_irrel 0 γ A base' brkStart brk b.liveCost b.peakCost st)
    rw [hfun]
  have hr : MallocngRoTablesA A = MallocngRoTablesA { A with base := base' } := rfl
  have hrt : MallocngRuntime A tp = MallocngRuntime { A with base := base' } tp := rfl
  rw [hr, hcore, hrt]

/-- **The reviewed environment. Because every component except the invariant reads only non-`base`
fields of the address record, changing `base` alone leaves the whole `MallocngEnv` unchanged. This
is the exact statement the sparse reduction needs: the stock view and the reviewer's view describe
the same environment. -/
theorem mallocngEnv_base_irrel (γ : GhostName) (A : MAddrs) (base' : BitVec 64)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) :
    MallocngEnv mallocngIface γ A tp brkStart b ivs s =
      (MallocngEnv mallocngIface γ { A with base := base' } tp brkStart b ivs s : SepProp) := by
  unfold MallocngEnv
  rw [mallocngHeap_base_irrel]

/-- **The two environments agree for the concrete interface.** `heapMallocngAddrs mpl` and the sparse view's
`mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)` differ only in `base`, so the
reviewed environment is the same at both for `mallocngIface`. This does not supply a bridge
for the arbitrary `J` in `AllocatorContract J mpl`. -/
theorem heapAllocator_env_base_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s =
      (MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s :
        SepProp) := by
  rw [heapAllocator_sparse_addrs]
  exact mallocngEnv_base_irrel γ (heapMallocngAddrs mpl) (mpl.base 42) tp brkStart b ivs s

/-- **The reviewed environment entails the sparse one and vice versa.**

`MallocngEnv` at the reviewed record and at the sparse stock record are the same assertion, so an
entailment that swaps one for the other holds in both directions with no side condition. This is the
form a composition uses: a caller holding the reviewed `heapCallSpec` precondition can hand an
entry contract the environment at whichever record that contract was proved for. -/
theorem heapAllocator_env_base_entails (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    (MallocngEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s ⊢
      MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s) ∧
    (MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s ⊢
      MallocngEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s) := by
  have h := heapAllocator_env_base_match mpl γ tp brkStart b ivs s
  exact ⟨h ▸ Entails.refl _, h ▸ Entails.refl _⟩

/-- The same concrete-only equality under the post-call interval existential. -/
theorem heapAllocator_postEnv_base_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s0 sf : State) :
    MallocngPostEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 sf =
      MallocngPostEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s0 sf := by
  simp only [MallocngPostEnv, heapAllocator_env_base_match]

/-- The records are genuinely unequal at every legal heap placement. Thus
record congruence cannot replace the missing arbitrary-interface heap law.
This does not refute an interface-specific environment equality: the concrete
one above holds despite this address-record inequality. -/
theorem heapAllocator_reviewed_sparse_addrs_ne (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    heapMallocngAddrs mpl ≠ mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl) := by
  intro heq
  have hb := congrArg (fun A : MAddrs => A.base) heq
  rw [heapAllocator_sparse_addrs] at hb
  change mpl.base 0 = mpl.base 42 at hb
  have hd := hp.blocks_disjoint 0 42 (by decide) (by decide) (by decide)
  have h0 : 0 < (alloyRlpHeapMultiLib.blocks[0]'(by decide)).code.length := by decide
  have h42 : 0 < (alloyRlpHeapMultiLib.blocks[42]'(by decide)).code.length := by decide
  unfold RangesDisjoint at hd
  rw [hb] at hd
  omega

end CaseStudies.AlloyRlp.Proofs
