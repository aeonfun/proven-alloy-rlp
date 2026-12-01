module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCall
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-! ## Chaining the growth step

`heapVecU8_growCall_to_realloc` runs the decoder and `grow_one` up to the real stock `realloc` entry;
`heapVecU8_realloc_call` is the allocator call itself; `heapVecU8_grow_resume` runs the return path
back. This module records the two address facts that let them meet, and the frame reconciliation the
allocator's entry precondition needs.

All three components are already proved. Joining them is composition only: the decoder's pre-state
carries the reviewed 8192-byte scratch region, which `heapU8_scratch_to_allocator_frame` splits so the
allocator's `stackFrameAt sp mallocngStackBytes` is one of its pieces, and the old block's ownership
comes from the loop's `RawVec` token, whose `pureWf` `heap_block_pureWf` derives from the interface. -/

/-- The allocator's exported entry address is the same block base the transport lemmas use. -/
theorem heapU8_allocator_entry_addr [RlpHeapPlaced] :
    heapPl52.base = heapMpl.base 52 ∧ heapPl44.base = heapMpl.base 44 ∧
      heapPl43.base = heapMpl.base 43 :=
  ⟨rfl, rfl, rfl⟩

/-- Block 12's program is hook-free and uses the standard supervisor, so it can call into block 52. -/
theorem heapU8_decoder_callable [RlpHeapPlaced] :
    (∀ pc, (alloyRlpHeapMultiLib.blockProgram heapMpl 12).externAt? pc = none) ∧
      (alloyRlpHeapMultiLib.blockProgram heapMpl 12).svc =
        (alloyRlpHeapMultiLib.blockProgram heapMpl 52).svc := by
  refine ⟨fun pc => by simp, rfl⟩

/-- **The scratch spare at the loop's own stack pointer.**

At the item loop the decoder's frame has already been pushed, so the loop's `sp` is the reviewed
contract's `m.sp - 128`. The 8064 spare bytes of `heapU8_scratch_split_growth` are then
`[sp - 8064, sp)`, and they split into the 6944 bytes below the growth path, the allocator's
1024-byte entry frame, `finish_grow`'s 32 bytes and `grow_one`'s 64 bytes.

This is the form a loop-level statement needs: everything is expressed at the same `sp` the loop's
locals use, and the allocator's `stackFrameAt` is one of the four pieces. -/
theorem heapU8_loop_scratch_frames (sp : BitVec 64) :
    memRegion (sp - 8064#64) 8064 =
      memRegion (sp - 8064#64) 6944 ∗
        stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        memRegion (sp - 96#64) 32 ∗ memRegion (sp - 64#64) 64 := by
  have h1 : sp - 8064#64 + 6944#64 = sp - 1120#64 := by bv_arith
  have h2 : sp - 1120#64 + 1024#64 = sp - 96#64 := by bv_arith
  have h3 : sp - 96#64 + 32#64 = sp - 64#64 := by bv_arith
  have hsf : stackFrameAt (sp - 96#64) mallocngStackBytes = memRegion (sp - 1120#64) 1024 := by
    rw [stackFrameAt_eq_memRegion (sp - 96#64) mallocngStackBytes (by decide)]
    have hs : (sp - 96#64) - BitVec.ofNat 64 mallocngStackBytes = sp - 1120#64 := by
      show (sp - 96#64) - 1024#64 = sp - 1120#64
      bv_arith
    rw [hs]
  rw [hsf]
  rw [show (8064 : Nat) = 6944 + (1024 + (32 + 64)) by decide,
    memRegion_split (sp - 8064#64) 6944 1120 (by decide), h1,
    show (1120 : Nat) = 1024 + 96 by decide,
    memRegion_split (sp - 1120#64) 1024 96 (by decide), h2,
    show (96 : Nat) = 32 + 64 by decide,
    memRegion_split (sp - 96#64) 32 64 (by decide), h3]

/-- **The allocator's stack frame is a piece of the loop's spare scratch.** The single entailment
a growth-step composition needs, with the 6944 remaining bytes and the two growth frames left for
the caller. -/
theorem heapU8_loop_scratch_to_allocator_frame (sp : BitVec 64) :
    memRegion (sp - 8064#64) 8064 ⊢
      stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        (memRegion (sp - 8064#64) 6944 ∗ memRegion (sp - 96#64) 32 ∗
          memRegion (sp - 64#64) 64) := by
  rw [heapU8_loop_scratch_frames]
  sep_entail

/-- **The optimizer's block token, as the allocator entry contract wants it.**

`allocatorReallocSpec`'s first `c_arg` is a `MutRef (CondOwn (OptOwn (MallocngInitBlock J γ)))` at
`some oldBlk`, whose interpretation at `some (sz, pfx)` is `MallocngInitBlock`'s: the live token at
`sz`, the initialized prefix and the untouched spare region. That is exactly what a `RawVec` holds,
so the loop's ownership triple *is* the allocator entry's argument assertion; nothing has to be
invented or weakened to satisfy it. -/
theorem heap_block_condOwn (J : MallocngIface) (γ : GhostName) (p : BitVec 64) (sz : Nat)
    (pfx : List (BitVec 8)) :
    (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock J γ))).interp p
        (some (some (sz, pfx))) =
      (J.Block γ p sz ∗ (p ↦ₛ pfx) ∗
        memRegion (p + BitVec.ofNat 64 pfx.length) (sz - pfx.length)) :=
  heap_initBlock_interp J γ p sz pfx

/-- The same, as the entailment a caller holding the ownership triple uses. -/
theorem heap_block_condOwn_entails (J : MallocngIface) (γ : GhostName) (p : BitVec 64)
    (sz : Nat) (pfx : List (BitVec 8)) :
    J.Block γ p sz ∗ (p ↦ₛ pfx) ∗
        memRegion (p + BitVec.ofNat 64 pfx.length) (sz - pfx.length) ⊢
      (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock J γ))).interp p
        (some (some (sz, pfx))) := by
  rw [heap_block_condOwn]
  exact Entails.refl _

/-- **The allocator entry's stack frame at the decoder's own entry state.**

At the decoder's growth call, `grow_one` is entered with `S = m.sp - 128` and the allocator with
`S - 96`, so the frame the reviewed contract asks for is `memRegion (m.sp - 1248) 1024`. The reviewed
scratch region provides it as one of five pieces, the others being the decoder's own frame, the two
growth frames and the 6944 bytes left over.

This is the reconciliation that lets a caller holding only the reviewed contract hand the allocator
its entry precondition. -/
theorem heapU8_allocator_frame_from_scratch (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ⊢
      stackFrameAt ((sp - 128#64) - 96#64) mallocngStackBytes ∗
        (memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 6944 ∗
          memRegion ((sp - 128#64) - 96#64) 32 ∗ memRegion ((sp - 128#64) - 64#64) 64 ∗
          memRegion (sp - 128#64) 128) := by
  rw [heapU8_scratch_to_allocator_frame, heapU8_allocator_stackFrame]
  refine Entails.trans (Entails.refl _) ?_
  sep_entail

/-- **The allocator entry precondition, built from the loop's own resources.**

At the decoder's `bl grow_one` the loop holds its `RawVec` (`[sp] = capacity`,
`[sp + 8] = data`), its other three locals, the read-only input, the reviewed 8192-byte scratch
region, the live block token for the current buffer with its initialized prefix and untouched
spare region, and the allocator environment. This lemma assembles exactly the reviewed `realloc`
entry precondition from those pieces, at the frame address `sp - 96` that `grow_one` and
`finish_grow` leave the allocator.

The 6944 remaining scratch bytes and the two growth frames stay with the caller, and the block
token is presented through `CondOwn (OptOwn (MallocngInitBlock …))` at `some (capacity, prefix)`,
which is the reviewed contract's own argument type — not a re-statement of it. -/
theorem heapU8_realloc_entry_pre {h : HeapContext} (mpl : MultiPlacement)
    (sp cursor data : BitVec 64) (capacity length remaining : Nat)
    (p : BitVec 64) (rest : List UInt8) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State) (pfx : List (BitVec 8)) :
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
            memRegion (sp - 64#64) 64))) := by
  have hframe := heapU8_loop_scratch_frames sp
  rw [heap_block_condOwn]
  sep_entail

/-- **The post-growth block token is the loop's next owned buffer.**

When the reviewed `realloc` succeeds it returns a fresh block of `max (2 * capacity) 8` bytes whose
initialized prefix is the old one truncated to the new size. That truncated prefix is again a
`RawVec` ownership triple, so the loop invariant is re-established by the allocator's own
postcondition; no separate "the allocation succeeded" premise is involved. This lemma records the
identification: `OptOwn (MallocngInitBlock …)`'s interpretation at `(newSize, kept)` *is*
`Block ∗ prefix ∗ spare`. -/
theorem heapU8_optOwn_block (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (newSize : Nat) (kept : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp data (some (newSize, kept)) =
      J.Block γ data newSize ∗ (data ↦ₛ kept) ∗
        memRegion (data + BitVec.ofNat 64 kept.length) (newSize - kept.length) := rfl

/-- The truncation in the reviewed `realloc` postcondition is the identity for a growth, because
the new size is at least the old prefix. This is the form the loop invariant needs: the allocator
hands the loop back exactly its own initialized bytes. -/
theorem heapU8_realloc_kept_of_growth (oldPfx : List (BitVec 8)) (newSize : Nat)
    (hlen : oldPfx.length ≤ newSize) :
    (((some (0, oldPfx) : Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take newSize =
      oldPfx := by
  simp only [Option.map_some, Option.getD_some, List.take_of_length_le hlen]

end CaseStudies.AlloyRlp.Proofs
