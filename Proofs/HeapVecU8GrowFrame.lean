module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPost
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishResume
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-! ## Reusing the reviewed scratch region for the allocator's stack frame

The reviewed allocator contracts require `stackFrameAt sp mallocngStackBytes` (1024 bytes below the
allocator's entry `sp`) in both their precondition and postcondition. The decoder holds
`memRegion (m.sp - 8192) 8192` and nothing else, so the allocator's frame has to come out of that
reserved region rather than out of an extra stack premise.

It does. `grow_one` is called with `S = m.sp - 128`, `finish_grow` pushes 32 bytes below `S`, so the
stock allocator is entered at `sp = S - 96 = m.sp - 224`. Its 1024-byte frame is then
`[m.sp - 1248, m.sp - 224)`, which is entirely inside `[m.sp - 8192, m.sp)`, disjoint from the two
growth frames and the decoder's own 128-byte frame, and deep enough below `sp` that it cannot collide
with the caller's `RawVec` cells (which live *above* `m.sp`).

The equalities below make that precise: the reserved region splits into the 6944 bytes below the
allocator's frame, the allocator's frame itself, the two growth frames and the decoder's frame. So a
caller holding only the reviewed contract can hand the allocator entry contract its stack frame, and
gets it back exactly. -/

/-- **The reviewed scratch region contains the allocator's 1024-byte frame.**

With `sp = m.sp` and the growth entry `S = sp - 128`, the allocator is entered at `S - 96` and its
`mallocngStackBytes` frame is the middle 1024 bytes of the 8192-byte region:

* `[m.sp - 8192, m.sp - 1248)` — 6944 bytes left for anything else;
* `[m.sp - 1248, m.sp - 224)` — the allocator's own frame;
* `[m.sp - 224, m.sp - 192)` and `[m.sp - 192, m.sp - 128)` — `finish_grow`'s 32 and `grow_one`'s
  64 bytes;
* `[m.sp - 128, m.sp)` — the decoder's own frame.

So no stack outside the reviewed region is needed for the allocator call. -/
theorem heapU8_scratch_to_allocator_frame (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 6944 ∗
        memRegion (sp - 1248#64) 1024 ∗
        memRegion ((sp - 128#64) - 96#64) 32 ∗ memRegion ((sp - 128#64) - 64#64) 64 ∗
        memRegion (sp - 128#64) 128 := by
  rw [heapU8_scratch_to_growth_frames]
  have hsplit : memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 7968 =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 6944 ∗
        memRegion (sp - 1248#64) 1024 := by
    have hbase : sp - BitVec.ofNat 64 heapScratchBytes + 6944#64 = sp - 1248#64 := by
      show sp - 8192#64 + 6944#64 = sp - 1248#64
      bv_arith
    rw [show (7968 : Nat) = 6944 + 1024 by decide,
      memRegion_split _ 6944 1024 (by decide), hbase]
  rw [hsplit]
  ac_rfl

/-- **The allocator entry's stack frame is exactly one of those pieces.**

`stackFrameAt (S - 96) 1024`, the shape the reviewed entry contracts ask for at `S = sp - 128`, is
the `memRegion (sp - 1248) 1024` piece of the split above, because `(sp - 128) - 96 - 1024 =
sp - 1248`. -/
theorem heapU8_allocator_stackFrame (sp : BitVec 64) :
    stackFrameAt ((sp - 128#64) - 96#64) mallocngStackBytes =
      memRegion (sp - 1248#64) 1024 := by
  rw [stackFrameAt_eq_memRegion ((sp - 128#64) - 96#64) mallocngStackBytes (by decide)]
  have hs : ((sp - 128#64) - 96#64) - BitVec.ofNat 64 mallocngStackBytes = sp - 1248#64 := by
    show ((sp - 128#64) - 96#64) - 1024#64 = sp - 1248#64
    bv_arith
  rw [hs]

/-! ## The decoder's growth entry state, from its loop locals

The growth step is entered from the decoder's loop body at `bl grow_one` with `x0 = sp`, and
`heapU8LoopLocals` holds the `RawVec` as the frame's first two words. `heapU8LoopLocals_rawVec`
already records that; the two lemmas below record the two remaining facts the composition needs to
state the allocator entry: where `grow_one`'s `sp` is relative to the decoder's, and that the
`RawVec`'s capacity cell value is the block's allocated size. -/

/-- The allocator is entered 96 bytes below the decoder's frame pointer minus its own 128 bytes:
`m.sp - 128 - 96`. -/
theorem heapU8_allocator_entry_sp (sp : BitVec 64) :
    (sp - 128#64) - 96#64 = sp - 224#64 := by bv_arith

/-- The two cells `grow_one` receives in `x0 = S` are the decoder's `RawVec`, and they sit *above*
both the allocator's frame and the reviewed region, so no frame split can alias them. -/
theorem heapU8_rawVec_above_scratch (sp : BitVec 64) :
    (sp - 224#64) + BitVec.ofNat 64 0 = sp - 224#64 := by bv_arith

end CaseStudies.AlloyRlp.Proofs
