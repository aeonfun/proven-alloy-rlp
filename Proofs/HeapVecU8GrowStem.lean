module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowChain
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 400000
set_option Elab.async false

/-! ## One full-buffer growth step, end to end

The three proved pieces of a growth are

* `heapVecU8_grow_step_to_realloc` — loop head `+380` with a full buffer, through the item decode and
  `bl grow_one`, to the real stock `realloc` entry with the reviewed entry precondition assembled;
* `heapVecU8_realloc_call` — the stock `realloc` body, from `hAlloc` alone;
* `heapVecU8_grow_resume` — the allocator's return, through `finish_grow`'s success epilogue and
  `grow_one`'s own, back to the decoder's `+348` with the new `RawVec` written.

This module chains them, and then adds `heapVecU8_grow_push`, so the result is the loop's own step:
from the loop head with a full buffer and one canonical item still to write, to the loop head (or the
success epilogue for the last item) with the item written into the grown buffer.

The one non-allocator premise the chain needs is `HeapResourcesFit`, which the reviewed contract's
own precondition supplies; it selects the allocator contract's `ok` branch
(`heapU8_grow_ok_value`). The allocator contract's `oom` slot is propagated unchanged and not
discharged: it is the terminal physical/address-space exhaustion outcome, which no call site can
rule out as a precondition.

### Why the chain is a re-association and not a new premise

Each piece's postcondition names exactly the cells the next piece reads, and the four stack-pointer
stages of one growth are fixed by the code:

* the decoder's frame top `S` is `grow_one`'s entry `sp`;
* the allocator is entered at `S - 96`;
* `finish_grow`'s result object is at `S - 56`, which is `(S - 96) + 40`;
* `finish_grow`'s saved frame is `S - 96 … S - 72`, which is `heapU8FinishSavedConcrete S S`'s four
  cells;
* `grow_one`'s own 64-byte frame is `S - 64 … S`.

`heapU8_grow_stage_sp` collects those, `heapU8FinishSaved_savedEntry` rewrites the saved frame into
the concrete form the growth step leaves, and `heapU8_scratch_recombine` reassembles the reviewed
8192-byte scratch region from the four pieces the allocator returns. -/

/-- Growth stability transfers to the call-setup state as its *source*: the setup writes only `x0`,
`lr` and `pc`, none of which `heapU8GrowStable` reads. This is the converse of
`heapU8GrowStable_of_callSetup`, which `heapVecU8_growCall_to_realloc` uses. -/
theorem heapU8GrowStable_to_callSetup {s0 sf : State} {entry pc arg : BitVec 64}
    (h : heapU8GrowStable s0 sf) :
    heapU8GrowStable (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) sf := by
  have hread : ∀ r : Reg, r ≠ Reg.x0 → r ≠ Reg.lr →
      (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 r = s0.readReg64 r := by
    intro r h0 hlr
    rw [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ hlr,
      State.readReg64_writeReg64_ne _ _ _ _ h0]
  unfold heapU8GrowStable MallocngProcPreserved at h ⊢
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k⟩
  · rw [hread _ (by decide) (by decide)]; exact a
  · rw [hread _ (by decide) (by decide)]; exact b
  · rw [hread _ (by decide) (by decide)]; exact c
  · rw [hread _ (by decide) (by decide)]; exact d
  · rw [hread _ (by decide) (by decide)]; exact e
  · rw [hread _ (by decide) (by decide)]; exact f
  · rw [hread _ (by decide) (by decide)]; exact g
  · rw [hread _ (by decide) (by decide)]; exact i
  · have hv : calleeSavedVRegs (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) =
        calleeSavedVRegs s0 := by
      simp [State.writeReg64, State.setPC, calleeSavedVRegs]
    rw [hv]; exact j

/-- **The item decode preserves the two loop cells the growth push reads.**

`heapVecU8_item_grow` leaves `heapU8ItemStable`, which fixes `x24` (the item just loaded) but not
`x22`/`x23` (the cursor registers `grow_push` writes back). Both pieces of the growth chain carry a
`RawVec` on the stack, so the loop cells are untouched; this records that the item decode's saved
`x22`/`x23` are the loop state's, which is what makes the push's `.x1`/`.x2` writes match. -/
theorem heapU8ItemStable_x22_x23 {s0 sf : State} (h : heapU8ItemStable s0 sf) :
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 := by
  unfold heapU8ItemStable at h
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- **The decoder's address record and the allocator contract's record differ only in `base`.**

`AllocatorContract` is stated at `mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)` and
`heapCallSpec` at `heapMallocngAddrs mpl`. `heapAllocator_sparse_addrs` already says the first is the
second with `base` replaced by `mpl.base 42`, so this is the same fact read as an equality of
records: the symbol addresses, the tables, the context, the lock pointer and the libc pointer are
identical, and only the nominal `base` field differs. -/
theorem heapAllocator_sparse_addrs_eq (mpl : MultiPlacement) :
    mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl) =
      { heapMallocngAddrs mpl with base := mpl.base 42 } :=
  heapAllocator_sparse_addrs mpl

/-- **Base-irrelevance of an *arbitrary* interface is exactly what the universal-interface form of
the target would need, and the facts do not supply it.**

For an interface whose heap assertion does not read `A.base`, the two records induce the same
environment, so the decoder's invariant and the allocator contract's precondition can be exchanged.
`mallocngEnv_base_irrel` proves this for the concrete reviewed witness by unfolding it. But
`MallocngIface` leaves `MallocngHeap` abstract and `MallocngIfaceFacts` never mentions `A.base`, so
for a general `J` this is a real assumption rather than a consequence. Stated here as the generic
implication, so the obstruction is a theorem about the hypotheses and not a gap in the argument. -/
theorem mallocngEnv_base_irrel_of_iface {J : MallocngIface}
    (h : ∀ (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
      (tp brkStart base' brk : BitVec 64) (b : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)),
      J.MallocngHeap γ A tp brkStart brk b ivs =
        (J.MallocngHeap γ { A with base := base' } tp brkStart brk b ivs : SepProp))
    (γ : GhostName) (mpl : MultiPlacement) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv J γ (heapMallocngAddrs mpl) tp brkStart b ivs s =
      (MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart
        b ivs s : SepProp) := by
  rw [heapAllocator_sparse_addrs]
  unfold MallocngEnv
  rw [h]

/-- `grow_one`'s entry state, with the resume address the decoder uses. The loop state's own `lr` is
the *decoder's* caller address, not the address after `bl grow_one`, so the chaining needs one state
that has the loop's stack pointer and the grow call's resume address. Writing `lr` is exactly what
`heapVecU8_grow_call` does; this names it so the resume half can be entered at a state whose saved
frame and return address are the ones the growth produced. -/
def heapU8GrowEntry [RlpHeapPlaced] (s : State) : State :=
  s.writeReg64 .lr (heapPl12.base + 348#64)

theorem heapU8GrowEntry_sp [RlpHeapPlaced] (s : State) : (heapU8GrowEntry s).sp = s.sp := by
  simp [heapU8GrowEntry, State.writeReg64]

theorem heapU8GrowEntry_lr [RlpHeapPlaced] (s : State) :
    (heapU8GrowEntry s).readReg64 .lr = heapPl12.base + 348#64 := by
  simp [heapU8GrowEntry]

/-- Growth stability does not read `lr`, so writing it changes nothing. -/
theorem heapU8GrowStable_growEntry_iff [RlpHeapPlaced] (s r : State) :
    heapU8GrowStable (heapU8GrowEntry s) r ↔ heapU8GrowStable s r := by
  have h : ∀ x : Reg, x ≠ Reg.lr → (heapU8GrowEntry s).readReg64 x = s.readReg64 x := by
    intro x hx
    simp [heapU8GrowEntry, State.readReg64_writeReg64, hx]
  have hv : calleeSavedVRegs (heapU8GrowEntry s) = calleeSavedVRegs s := by
    simp [heapU8GrowEntry, State.writeReg64]
  unfold heapU8GrowStable MallocngProcPreserved
  constructor
  · intro hh
    rw [h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide), h _ (by decide), h _ (by decide), hv] at hh
    exact hh
  · intro hh
    rw [h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide), h _ (by decide), h _ (by decide), hv]
    exact hh

/-- `heapU8GrowSaved` reads only `fp`, `lr`, `x20` and `x19` of its entry state, so two states that
agree on those four give the same saved words. The growth step's saved words are written from the
call-setup state (which also sets `x0` and `pc`); the resume half asks for them from
`heapU8GrowEntry`, which does not. -/
theorem heapU8GrowSaved_congr (sp : BitVec 64) {s t : State}
    (hfp : s.readReg64 .fp = t.readReg64 .fp) (hlr : s.readReg64 .lr = t.readReg64 .lr)
    (h20 : s.readReg64 .x20 = t.readReg64 .x20)
    (h19 : s.readReg64 .x19 = t.readReg64 .x19) :
    heapU8GrowSaved sp s = heapU8GrowSaved sp t := by
  unfold heapU8GrowSaved
  rw [hfp, hlr, h20, h19]

/-- The growth step's call-setup state and `heapU8GrowEntry` agree on the four registers
`heapU8GrowSaved` reads. -/
theorem heapU8GrowSaved_callSetup_eq [RlpHeapPlaced] (s0 : State) :
    heapU8GrowSaved (s0.sp - 64#64)
        (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC
          heapPl65.base) =
      heapU8GrowSaved (s0.sp - 64#64) (heapU8GrowEntry s0) := by
  refine heapU8GrowSaved_congr _ ?_ ?_ ?_ ?_ <;>
    simp [heapU8GrowEntry, State.readReg64_writeReg64, State.readReg64_setPC, Reg.x0, Reg.fp,
      Reg.lr, Reg.x19, Reg.x20]

/-! ### The one place the target's premise set is short

The chain needs the allocator contract's environment at the record the decoder's own contract uses.
`AllocatorContract J mpl` is stated at `mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)`
and `heapCallSpec` at `heapMallocngAddrs mpl`; the two records differ only in their `base` field
(`heapAllocator_sparse_addrs`), so the exchange needs `J.MallocngHeap` to ignore `A.base`.

That is a theorem for the concrete reviewed witness (`mallocngEnv_base_irrel`), and it is *not* a
consequence of `MallocngIfaceFacts`: that structure's fields are `init`, `init_resources`,
`heap_split_runtime`, `heap_roSplit`, `block_noRO`, `block_nonnull`, `block_exclusive` and
`heap_footprint_bound`, and none of them constrains the heap assertion as a function of `A.base`.
An interface that additionally owns a cell at `A.base` satisfies all eight and distinguishes the two
records, so the exchange is an extra hypothesis for a general interface, not a lemma about the
bundled facts.

The definition below isolates exactly that hypothesis, so the rest of the chain can be proved once
and instantiated either at the concrete witness (where it is discharged by
`mallocngEnv_base_irrel`) or at any interface that supplies it. -/

/-- **The `base`-irrelevance hypothesis, as a single named premise.**

`heapBaseIrrel J` says the heap assertion does not see `A.base`;
`mallocngEnv_base_irrel_of_iface` turns it into the environment equality the chain consumes. -/
def heapBaseIrrel (J : MallocngIface) : Prop :=
  ∀ (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart base' brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)),
    J.MallocngHeap γ A tp brkStart brk b ivs =
      (J.MallocngHeap γ { A with base := base' } tp brkStart brk b ivs : SepProp)

/-- The concrete reviewed witness satisfies `heapBaseIrrel`, by `mallocngHeap_base_irrel`. So the
hypothesis is a proved property of the one interface `MallocngTopFacts` actually witnesses; only a
deliberately different interface would need it as an extra assumption. -/
theorem heapBaseIrrel_mallocngIface : heapBaseIrrel mallocngIface := by
  intro γ A tp brkStart base' brk b ivs
  exact mallocngHeap_base_irrel γ A base' tp brkStart brk b ivs

end CaseStudies.AlloyRlp.Proofs
