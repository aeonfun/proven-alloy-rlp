module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishResume
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-! ## Joining the decoder's growth call to the stock allocator entry

The three pieces of the growth call are proved separately:

* `heapVecU8_item_grow` runs the decoder's loop body to `+340`, the `bl grow_one` site, holding
  `heapU8LoopLocals` for the current `RawVec`;
* `heapVecU8_grow_call` executes the two-instruction call setup, leaving the exact state
  `heapPl65.base` will run with;
* `heapVecU8_grow_to_realloc` / `heapVecU8_grow_to_malloc` run `grow_one` through `finish_grow`
  to the real stock musl entry.

Putting them together needs two facts about how the pieces meet, proved here: the `RawVec` that
`grow_one` is handed is the decoder frame's own first two words, and the growth-stability relation
`heapU8GrowStable` is insensitive to the call setup's two register writes. -/

/-- **`grow_one`'s `RawVec` is the decoder frame's first two words.**

`heapU8LoopLocals` holds the decoder's `RawVec` as `[sp] = capacity` and `[sp + 8] = data`, and
`heapVecU8_grow_call` passes `x0 = sp`. So the first two words of the loop locals *are* the
`(vec ↦ capacity) ∗ (vec + 8 ↦ data)` pair `grow_one` takes, with `vec` the decoder's own stack
pointer. The decoder's other three locals and any read-only input are untouched by the call. -/
theorem heapU8LoopLocals_rawVec (sp cursor data : BitVec 64) (capacity length remaining : Nat) :
    heapU8LoopLocals sp cursor data capacity length remaining ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        (((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((sp + 24#64) ↦₆₄ cursor) ∗
          ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining)) := by
  unfold heapU8LoopLocals
  sep_frame

/-- **The call setup does not disturb growth stability.**

`heapVecU8_grow_call` only writes `x0` and `lr` and sets the program counter.
`heapU8GrowStable` records `x21`–`x28`, the callee-saved vector registers and
`MallocngProcPreserved`, none of which those two register writes touch. So stability stated about
the call-setup state is stability about the decoder state that issued the call, which is the form
the decoder-side statements use. -/
theorem heapU8GrowStable_of_callSetup (s0 sf : State) (entry pc : BitVec 64) (arg : BitVec 64) :
    heapU8GrowStable (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) sf →
      heapU8GrowStable s0 sf := by
  unfold heapU8GrowStable MallocngProcPreserved
  simp_all

/-- The call setup leaves the stack pointer, stack alignment and the `RawVec` pointer alone, so
`grow_one` can be entered at the call-setup state with the decoder's own `sp` as its `RawVec`
address. -/
theorem heapU8CallSetup_sp (s0 : State) (entry pc arg : BitVec 64) :
    (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).sp = s0.sp ∧
      ((((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).spAligned = s0.spAligned) ∧
      ((((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 .x0 = arg) := by
  simp [State.spAligned]

/-- The caller-side residue the growth call must hand back: the decoder's three untouched loop
locals and its read-only input. The `RawVec` cells themselves are consumed (the growth rewrites
them), and everything below `sp` is returned as `grow_one`'s and `finish_grow`'s frames. -/
def heapU8GrowResidue (sp cursor : BitVec 64) (length remaining : Nat)
    (p : BitVec 64) (rest : List UInt8) : SepProp :=
  ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((sp + 24#64) ↦₆₄ cursor) ∗
    ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
    pointsToBytesRO p (rest.map UInt8.toBitVec)

/-- **The decoder's growth call through to the real stock `realloc` entry.**

This is the whole growth call in one `SepWP`: from the decoder's `bl grow_one` at `+340`, through
the two-instruction call setup, `grow_one`'s prologue and capacity selection, `finish_grow`'s
clamp and `cbz`, and the unmodified System shim, to the actual stock musl `realloc` at
`heapMpl.base 52` with `x0` the old data pointer and `x1 = max (2 * capacity) 8`.

The precondition is the decoder's own loop frame: its `RawVec` as `[sp] = capacity` and
`[sp + 8] = data` (the position `grow_one` is handed in `x0`), its other three locals, the
read-only input bytes, and the two growth frames taken from the reviewed 8192-byte scratch
region. So no allocator contract, hook or extra stack premise enters: the only remaining
obligation is what stock `realloc` itself does. -/
theorem heapVecU8_growCall_to_realloc [RlpHeapPlaced] (s0 : State)
    (cursor data p : BitVec 64) (capacity length remaining : Nat)
    (rest : List UInt8)
    (hcap : capacity < 2^62) (hpos : 0 < capacity)
    (hpc : s0.pc = heapPl12.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 52) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 96#64) 32 ∗ memRegion (s0.sp - 64#64) 64 ∗
        heapU8GrowResidue s0.sp cursor length remaining p rest)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
            ((s0.sp + 8#64) ↦₆₄ data ∗
              memRegion (s0.sp - 56#64) 24 ∗
                heapU8FinishSavedConcrete s0.sp s0.sp capacity ∗
                  memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64)
                    (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
                      (heapPl12.base + 348#64)).setPC heapPl65.base)) ∗
          heapU8GrowResidue s0.sp cursor length remaining p rest)) := by
  have hrv := heapU8LoopLocals_rawVec s0.sp cursor data capacity length remaining
  have hsetup := heapVecU8_grow_call s0 hpc hrun
  have hsp0 := (heapU8CallSetup_sp s0 (heapPl12.base + 348#64) heapPl65.base s0.sp)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl65.base) hcl
  -- the setup consumes nothing and leaves exactly the state `grow_one` starts in
  refine SepWP.bind_sepPost hsetup
    (F := (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      memRegion (s0.sp - 96#64) 32 ∗ memRegion (s0.sp - 64#64) 64 ∗
      heapU8GrowResidue s0.sp cursor length remaining p rest)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  · intro sm hpcm hrunm hsm
    subst hsm
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl12.base + 348#64)).setPC heapPl65.base).spAligned = true := by
      rw [hsp0.2.1]; exact hsp
    have harg : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl12.base + 348#64)).setPC heapPl65.base).readReg64 .x0 = s0.sp := hsp0.2.2
    apply MultiPlacedLib.sepWP_of_other_block (j := 65) (by decide) hclm
    have hgr := heapVecU8_grow_to_realloc _ _ data capacity hcap hpos rfl hrunm hspal harg hclm
    rw [hsp0.1] at hgr
    -- the frame is exactly what `grow_one` needs: its `RawVec` plus both growth frames
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hgr (F := heapU8GrowResidue s0.sp cursor length remaining p rest)))
      ?_ (by wp_close_oom_default)
    · sep_entail
    · intro sf2 Pf2 hpc2 hrun2 hpost2
      rcases hpost2 with ⟨⟨hsp2, h0, h1, h19, h20, hlr2, hstable⟩, hQ⟩
      have hst0 : heapU8GrowStable s0 sf2 :=
        heapU8GrowStable_of_callSetup s0 sf2 (heapPl12.base + 348#64) heapPl65.base s0.sp
          hstable
      refine ⟨⟨hsp2, h0, h1, h19, h20, hlr2, hst0⟩, ?_⟩
      exact Entails.trans hQ (by sep_entail)

/-- **The first-allocation twin.**

With `capacity = 0` the same call reaches the real stock musl `malloc` instead: `finish_grow`'s
`cbz x1` takes the allocation branch, the compiler marker and System alloc shim run, and the
request is the `RawVec` minimum `max (2 * 0) 8 = 8`. This is the decoder's very first growth, so
there is no old buffer to hand over and `x0` at the stock entry is the requested size. -/
theorem heapVecU8_growCall_to_malloc [RlpHeapPlaced] (s0 : State)
    (cursor data p : BitVec 64) (capacity0 : Nat) (length remaining : Nat) (hzero : capacity0 = 0)
    (rest : List UInt8)
    (hpc : s0.pc = heapPl12.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 44) s0
      ((s0.sp ↦₆₄ (BitVec.ofNat 64 capacity0)) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 96#64) 32 ∗ memRegion (s0.sp - 64#64) 64 ∗
        heapU8GrowResidue s0.sp cursor length remaining p rest)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 (max (2 * capacity0) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity0) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 100#64 ∧ heapU8GrowStable s0 sf)
        ((s0.sp ↦₆₄ (BitVec.ofNat 64 capacity0)) ∗
            ((s0.sp + 8#64) ↦₆₄ data ∗
              memRegion (s0.sp - 56#64) 24 ∗
                heapU8FinishSavedConcrete s0.sp s0.sp capacity0 ∗
                  memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64)
                    (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
                      (heapPl12.base + 348#64)).setPC heapPl65.base)) ∗
          heapU8GrowResidue s0.sp cursor length remaining p rest)) := by
  have hsetup := heapVecU8_grow_call s0 hpc hrun
  have hsp0 := (heapU8CallSetup_sp s0 (heapPl12.base + 348#64) heapPl65.base s0.sp)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl65.base) hcl
  refine SepWP.bind_sepPost hsetup
    (F := (s0.sp ↦₆₄ (BitVec.ofNat 64 capacity0)) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      memRegion (s0.sp - 96#64) 32 ∗ memRegion (s0.sp - 64#64) 64 ∗
      heapU8GrowResidue s0.sp cursor length remaining p rest)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_
  · intro sm hpcm hrunm hsm
    subst hsm
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl12.base + 348#64)).setPC heapPl65.base).spAligned = true := by
      rw [hsp0.2.1]; exact hsp
    have harg : (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl12.base + 348#64)).setPC heapPl65.base).readReg64 .x0 = s0.sp := hsp0.2.2
    apply MultiPlacedLib.sepWP_of_other_block (j := 65) (by decide) hclm
    have hgr := heapVecU8_grow_to_malloc _ _ data capacity0 (by omega) hzero rfl hrunm
      hspal harg hclm
    rw [hsp0.1] at hgr
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hgr (F := heapU8GrowResidue s0.sp cursor length remaining p rest)))
      ?_ (by wp_close_oom_default)
    · sep_entail
    · intro sf2 Pf2 hpc2 hrun2 hpost2
      rcases hpost2 with ⟨⟨hsp2, h0, h19, h20, hlr2, hstable⟩, hQ⟩
      have hst0 : heapU8GrowStable s0 sf2 :=
        heapU8GrowStable_of_callSetup s0 sf2 (heapPl12.base + 348#64) heapPl65.base s0.sp
          hstable
      refine ⟨⟨hsp2, h0, h19, h20, hlr2, hst0⟩, ?_⟩
      exact Entails.trans hQ (by sep_entail)

/-! ## The growth step's decomposition

The growth step is now proved end to end except for exactly one call: the stock allocator's own
body. The two ends are both machine-level statements about the real exported code:

* `heapVecU8_growCall_to_realloc` / `heapVecU8_growCall_to_malloc` carry the decoder's `bl` at
  `+340` to the true stock entry;
* `heapVecU8_grow_resume` carries the allocator's return at `finish_grow +44` back through both
  epilogues and both frame pops.

What is left between them is `subroutine_ok` for stock blocks 13 (`realloc`) and 4 (`malloc`).
`heapU8ReallocCallee` names the shape the first needs, so the gap is a single, checkable
statement at the real entry rather than an implicit assumption. -/
def heapU8ReallocCallee (s0 sf : State) : Prop :=
  sf.readReg64 .x0 ≠ 0#64 ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
    CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf

/-- The gap has machine content, not just plumbing: `grow_one` branches to `handle_alloc_error`
when `finish_grow` reports the error tag, so the callee statement's non-null `x0` is exactly what
rules out the panic tail `heapVecU8_grow_fail_branch` reaches. -/
theorem heapU8ReallocCallee_ne (s0 sf : State) (h : heapU8ReallocCallee s0 sf) :
    sf.readReg64 .x0 ≠ 0#64 := h.1

end CaseStudies.AlloyRlp.Proofs
