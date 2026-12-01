module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowJoin

@[expose] public section
namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib CaseStudies.AlloyRlp.Proofs
open VerifiedLibraries.Mallocng

/-! Contract checks for the growth step's frame and ownership reconciliation. -/

/-- The reviewed 8192-byte scratch region leaves 8064 bytes at the loop's own stack pointer, and
those split into the allocator's entry frame plus the two growth frames. -/
example (sp : BitVec 64) :
    memRegion (sp - 8064#64) 8064 =
      memRegion (sp - 8064#64) 6944 ∗
        stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        memRegion (sp - 96#64) 32 ∗ memRegion (sp - 64#64) 64 :=
  heapU8_loop_scratch_frames sp

/-- Reading it the other way: the allocator's entry stack frame is a piece of that scratch, with
nothing outside the reviewed contract required. -/
example (sp : BitVec 64) :
    memRegion (sp - 8064#64) 8064 ⊢
      stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        (memRegion (sp - 8064#64) 6944 ∗ memRegion (sp - 96#64) 32 ∗
          memRegion (sp - 64#64) 64) :=
  heapU8_loop_scratch_to_allocator_frame sp

/-- A live block token at the current capacity, with its initialized prefix and untouched spare
region, *is* the reviewed `realloc` contract's own `CondOwn (OptOwn (MallocngInitBlock …))`
argument. No separate ownership assertion is invented for the growth call. -/
example (J : MallocngIface) (γ : GhostName) (p : BitVec 64) (sz : Nat)
    (pfx : List (BitVec 8)) :
    J.Block γ p sz ∗ (p ↦ₛ pfx) ∗ memRegion (p + BitVec.ofNat 64 pfx.length) (sz - pfx.length) ⊢
      (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock J γ))).interp p
        (some (some (sz, pfx))) :=
  heap_block_condOwn_entails J γ p sz pfx

/-- The `realloc` entry precondition assembled from the loop's own resources: the `RawVec` cells,
the other loop locals, the read-only input, the scratch region (split), the owned buffer and the
allocator environment. -/
example {h : HeapContext} (mpl : MultiPlacement) (sp cursor data p : BitVec 64)
    (capacity length remaining : Nat) (rest : List UInt8) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (pfx : List (BitVec 8)) :
    ((sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        heapU8GrowResidue sp cursor length remaining p rest ∗
        memRegion (sp - 8064#64) 8064 ∗
        (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
          memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0) ⊢
      ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock h.iface h.γ))).interp
          data (some (some (capacity, pfx))) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 ∗
        stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        ((sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
          heapU8GrowResidue sp cursor length remaining p rest ∗
          (memRegion (sp - 8064#64) 6944 ∗ memRegion (sp - 96#64) 32 ∗
            memRegion (sp - 64#64) 64))) :=
  heapU8_realloc_entry_pre mpl sp cursor data capacity length remaining p rest tp brkStart b ivs
    s0 pfx

/-- The allocator hands the loop back exactly its own initialized bytes: the reviewed
postcondition's `take newSize` is the identity at a growth. -/
example (oldPfx : List (BitVec 8)) (newSize : Nat) (hlen : oldPfx.length ≤ newSize) :
    (((some (0, oldPfx) : Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take newSize =
      oldPfx :=
  heapU8_realloc_kept_of_growth oldPfx newSize hlen

/-- The post-growth ownership is again a `Block ∗ prefix ∗ spare` triple, i.e. the loop invariant
is re-established by the allocator's own postcondition rather than by an assumption. -/
example (J : MallocngIface) (γ : GhostName) (data : BitVec 64) (newSize : Nat)
    (kept : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp data (some (newSize, kept)) =
      J.Block γ data newSize ∗ (data ↦ₛ kept) ∗
        memRegion (data + BitVec.ofNat 64 kept.length) (newSize - kept.length) :=
  heapU8_optOwn_block J γ data newSize kept

end CaseStudies.AlloyRlp.Testing
