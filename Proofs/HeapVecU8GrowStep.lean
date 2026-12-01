module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowFrame
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- The interface `hAlloc` is stated at, named once so the composition statements stay short. -/
abbrev heapAllocIface : MallocngIface := mallocngIface

/-! ## The old block's pure facts come out of the interface, not out of a premise

The reviewed `realloc` entry contract requires `CondOwn (OptOwn (MallocngInitBlock J γ))`'s `pureWf`
of the *old* block, i.e. `p ≠ 0`, `16 ∣ p.toNat`, `p.toNat + sz < 2^64` and `pfx.length ≤ sz`. A
caller that holds the live token `J.Block γ p sz` gets all four from the interface itself:
`MallocngIfaceFacts.block_noWrap` is `J.Block γ p n ⊢ ⌜p.toNat + n ≤ 2^64⌝ ∗ J.Block γ p n`, and
`block_nonnull` is `J.Block γ p n ⊢ ⌜p ≠ 0 ∧ 16 ∣ p.toNat ∧ p.toNat + n ≤ 2^48 ∧ n ≤
MallocngMaxAllocSize⌝ ∗ J.Block γ p n`.

So the growth step needs no premise about its own buffer: it needs to *hold* the token, which is
what a decoding loop with an owned `RawVec` does, and the interface facts turn that into the
allocator's `pureWf`. This module records the extraction once. -/

/-- The `pureWf` proposition the reviewed `realloc` contract asks of the old block, named so the
extraction below reads as an assertion about it. -/
def heapOldBlockWf (J : MallocngIface) (γ : GhostName) (p : BitVec 64) (sz : Nat)
    (pfx : List (BitVec 8)) : Prop :=
  (Arm64.CType.OptOwn (MallocngInitBlock J γ)).pureWf p (some (sz, pfx))

/-- `heapOldBlockWf` is the four conjuncts spelled out. -/
theorem heapOldBlockWf_iff (J : MallocngIface) (γ : GhostName) (p : BitVec 64) (sz : Nat)
    (pfx : List (BitVec 8)) :
    heapOldBlockWf J γ p sz pfx ↔
      (p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + sz < 2^64 ∧ pfx.length ≤ sz) := by
  show (Arm64.CType.OptOwn (MallocngInitBlock J γ)).pureWf p (some (sz, pfx)) ↔ _
  rw [heap_initBlock_pureWf]

/-- **Holding a live block token yields the old block's `pureWf` facts.** The token comes back
unchanged, so a caller can keep using it.

The pfx-length conjunct is the caller's own: a `RawVec` holds `length ≤ capacity` bytes, which is
the loop invariant's business. The other three come from the interface. -/
theorem heap_block_pureWf (J : MallocngIface) (facts : MallocngIfaceFacts J) (γ : GhostName)
    (p : BitVec 64) (sz : Nat) (pfx : List (BitVec 8))
    (hlen : pfx.length ≤ sz) :
    J.Block γ p sz ⊢ ⌜heapOldBlockWf J γ p sz pfx⌝ ∗ J.Block γ p sz := by
  rw [heapOldBlockWf_iff]
  refine Entails.trans (facts.block_nonnull γ p sz) ?_
  refine Entails.pure_left fun h1 => ?_
  exact Entails.pure_right ⟨h1.1, h1.2.1, by omega, hlen⟩ (Entails.refl _)

/-- The same extraction at the reviewed record, which is what the decoder's contract uses. -/
theorem heap_block_pureWf_reviewed {h : HeapContext} (facts : MallocngIfaceFacts h.iface)
    (p : BitVec 64) (sz : Nat) (pfx : List (BitVec 8))
    (hlen : pfx.length ≤ sz) :
    h.iface.Block h.γ p sz ⊢ ⌜heapOldBlockWf h.iface h.γ p sz pfx⌝ ∗ h.iface.Block h.γ p sz :=
  heap_block_pureWf h.iface facts h.γ p sz pfx hlen

end CaseStudies.AlloyRlp.Proofs
