module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowJoin
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowStepJoin
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 400000
set_option Elab.async false

/-! ## Chaining the growth step onto the stock allocator call

Three proved pieces describe the decoder's growth:

* `heapVecU8_grow_step_to_realloc` — loop head `+380` with a full buffer, through the item decode and
  `bl grow_one`, to the real stock `realloc` entry, with the reviewed entry precondition assembled;
* `heapVecU8_realloc_call` — the stock `realloc` body as one `SepWP`, from `hAlloc` alone;
* `heapVecU8_grow_resume` — the allocator's return, through `finish_grow`'s success epilogue and
  `grow_one`'s own, back to the decoder's `+348`.

Two structural facts stand between them, and this module proves both:

* the growth step is stated over the *rebased* block-12 program (`heapPC12.rebase heapPl12.base`) so
  the generated `wp` lemmas fire, while the allocator call is stated over the *multi-library* block
  program (`alloyRlpHeapMultiLib.blockProgram heapMpl 12`). The two programs have the same base, the
  same code and no hooks, so a `SepWP` over one is a `SepWP` over the other;
* the resume half needs `finish_grow`'s *entry* state explicitly (`ef` in `heapVecU8_grow_resume`),
  because it rewrites `finish_grow`'s saved frame to `heapU8FinishSavedConcrete`. The composed
  `heapVecU8_grow_to_realloc` does not expose it, so the step is re-run through `heapVecU8_grow_enter`
  — which does — instead of through the composed form.

Neither fact assumes anything about the allocator: they are program identity and re-association of
the same proved instructions. -/

/-! ### The rebased block-12 program and the multi-library block-12 program -/

/-- The two block-12 program forms agree on the supervisor-call handler. `heapPC12` is the block's
own placed program, which defaults to `Syscall.standard`, exactly as the multi-library form does. -/
theorem heapPC12_svc_eq [RlpHeapPlaced] : heapPC12.svc = Syscall.standard := rfl

/-- **A `SepWP` over the rebased block-12 program is a `SepWP` over the multi-library block program.**

The rebased form exists so the generated fetch lemmas fire; the multi-library form is what
`subroutine_ok` and the allocator call are stated over. Both are hook-free and share the standard
supervisor, and the rebased form's `CodeLoaded` follows from the library's, so the switch is
`SepWP.of_sameHooks` with no extra premise beyond the library's `CodeLoaded` at the start state. -/
theorem heapU8_sepWP_block12_of_rebase [RlpHeapPlaced] {target : BitVec 64} {s : State}
    {Pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (hcl : MultiPlacedLib.CodeLoaded alloyRlpHeapMultiLib heapMpl s.mem)
    (h : SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) target s Pre post oom) :
    SepWP (MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 12) target s Pre post oom :=
  SepWP.of_sameHooks
    (P := MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 12)
    (Q := heapPC12.rebase heapPl12.base (fun _ => none))
    (fun pc => (PlacedLib.externAt?_program_rebase_none heapLib12 heapPl12 heapPl12.base pc).trans
      (MultiPlacedLib.externAt?_blockProgram_none alloyRlpHeapMultiLib heapMpl 12 pc).symm)
    heapPC12_svc_eq (hcl 12 (by decide)) h

/-! ### Excursions into the grown buffer's ownership

The growth step's postcondition names the old buffer's ownership as the reviewed contract's
`CondOwn (OptOwn (MallocngInitBlock …))` argument at `some (some (capacity, pfx))`. The allocator
call consumes exactly that argument and returns the new ownership at `some (newSize, kept)`. Both
shapes are already proved (`heap_block_condOwn`, `heapU8_optOwn_block`), so the chain only has to
match addresses. -/

/-- The buffer `grow_one` is entered with is the decoder's own frame top: `heapU8LoopLocals` puts
the `RawVec` at `[sp]`/`[sp + 8]` and `heapVecU8_grow_call` passes `x0 = sp`. -/
theorem heapU8_grow_vec_is_sp [RlpHeapPlaced] (s0 : State) :
    (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC heapPl65.base).readReg64
      .x0 = s0.sp := rfl

/-- The allocator is entered 96 bytes below the grow entry, so the resume half's result object
`sp + 40` at the return state is the growth step's `sp - 56` at the grow entry. -/
theorem heapU8_resume_result_object (S : BitVec 64) :
    (S - 96#64) + 40#64 = S - 56#64 := by bv_arith

/-- `finish_grow`'s saved frame sits at `S - 96`, and the allocator's return state's `sp` is that
same address; the growth step and the resume half agree. -/
theorem heapU8_resume_saved_frame (S : BitVec 64) :
    (S - 96#64) - 32#64 = S - 128#64 := by bv_arith

/-- The allocator's return state is `finish_grow`'s entry state minus its 32-byte frame, which is
exactly `heapVecU8_grow_resume`'s `hspf`. -/
theorem heapU8_resume_sp_step (S : BitVec 64) :
    (S - 32#64) - 32#64 = S - 64#64 := by bv_arith

/-- `grow_one`'s entry stack pointer is the decoder's own, so the resume half's `entry.sp` is the
loop's `sp` and `heapU8FinishSavedConcrete` is stated at the same address as in the growth step. -/
theorem heapU8_resume_entry_sp (S : BitVec 64) :
    ((S - 96#64) - 32#64) - 32#64 = S - 160#64 ∧ S - 64#64 - 64#64 = S - 128#64 :=
  ⟨by bv_arith, by bv_arith⟩

/-! ### The scratch region comes back whole

The growth step consumes the reviewed 8192-byte scratch region's spare 8064 bytes and the resume
half returns them, but at four different statements: the 6944 bytes below the allocator, the
allocator's own 1024-byte frame, `finish_grow`'s 32 and `grow_one`'s 64. Their sum is the region, so
a loop invariant can carry the single `memRegion (S - 8064) 8064` across a growth instead of tracking
four pieces. -/

/-- The four returned pieces recombine into the 8064 spare bytes the loop's invariant carries. -/
theorem heapU8_scratch_recombine (S : BitVec 64) :
    memRegion (S - 8064#64) 6944 ∗ stackFrameAt (S - 96#64) mallocngStackBytes ∗
        memRegion (S - 96#64) 32 ∗ memRegion (S - 64#64) 64 =
      memRegion (S - 8064#64) 8064 := by
  rw [heapU8_loop_scratch_frames S]

/-- The same as the entailment a resume composition closes with: the four pieces it has in hand
entail the region the loop invariant wants. -/
theorem heapU8_scratch_recombine_entails (S : BitVec 64) :
    (memRegion (S - 8064#64) 6944 ∗ stackFrameAt (S - 96#64) mallocngStackBytes ∗
        memRegion (S - 96#64) 32 ∗ memRegion (S - 64#64) 64) ⊢
      memRegion (S - 8064#64) 8064 := by
  rw [heapU8_scratch_recombine S]
  exact Entails.refl _

/-! ### The grown buffer keeps exactly its own initialized bytes

`allocatorReallocSpec` hands back the old prefix truncated to the new request. For a growth that
truncation is the identity — the request is `max (2 * capacity) 8 ≥ capacity ≥ pfx.length` — so the
loop invariant's prefix is literally the same list it held before, which is what lets the invariant be
re-established by rewriting rather than by a case split. -/

/-- **The `realloc` postcondition's kept prefix is the old prefix, for a growth.**

`oldBlk` is the loop's own `(capacity, pfx)` and the new request is `max (2 * capacity) 8`, which is
at least `capacity` and therefore at least `pfx.length`. So the truncation the allocator's
postcondition performs is the identity. -/
theorem heapU8_realloc_kept (capacity : Nat) (pfx : List (BitVec 8)) (newSize : Nat)
    (hlen : pfx.length ≤ capacity) (hcap : capacity ≤ newSize) :
    ((((some (capacity, pfx) : Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take
        newSize) = pfx := by
  simp only [Option.map_some, Option.getD_some]
  exact List.take_of_length_le (Nat.le_trans hlen hcap)

/-- The value `grow_one` requests is at least the old capacity, so the identity above applies at the
exact request the growth issues. -/
theorem heapU8_grow_request_ge (capacity : Nat) : capacity ≤ max (2 * capacity) 8 := by
  have htwo : capacity ≤ 2 * capacity := by omega
  exact Nat.le_trans htwo (Nat.le_max_left _ _)

/-- The three stack-pointer stages of a growth, at one `S`: the allocator is entered at `S - 96`,
`finish_grow`'s epilogue returns to `S - 96` with its result object at `S - 56`, `grow_one`'s own
epilogue returns to `S` and `finish_grow`'s entry frame is `S - 64`. -/
theorem heapU8_grow_stage_sp (S : BitVec 64) :
    (S - 96#64) + 64#64 = S - 32#64 ∧
      ((S - 96#64) - 32#64) + 32#64 = S - 96#64 ∧
      (S - 96#64) + 40#64 = S - 56#64 ∧
      (S - 64#64) + 32#64 = S - 32#64 :=
  ⟨by bv_arith, by bv_arith, by bv_arith, by bv_arith⟩

/-! ### The resume half without the intermediate entry state

`heapVecU8_grow_resume` takes `finish_grow`'s entry state `ef` and asks for `ef.sp = entry.sp - 64`
and `s0.sp = ef.sp - 32`. But `heapU8FinishSaved s0.sp ef` reads only `ef`'s `fp`, `lr`, `x20` and
`x19`, and `ef.sp` is used only to derive `s0.sp = entry.sp - 96`. So the two `sp` equations can be
replaced by the single fact `s0.sp = entry.sp - 96`, and everything else by the four register facts
the allocator's return state actually carries.

That matters for the chaining: the growth step's postcondition already names the concrete saved
cells, so a resume variant stated this way needs no witness state at all. -/

/-- `finish_grow`'s saved frame, stated from the allocator's own `sp` and the four values it holds,
without naming `finish_grow`'s entry state. Same cells as `heapU8FinishSaved_concrete`, with the
single `sp` relation the composition has. -/
theorem heapU8FinishSaved_of_regs [RlpHeapPlaced] {s0 ef : State} {S vec : BitVec 64}
    {capacity : Nat}
    (hsp : s0.sp = S - 96#64) (hfp : ef.readReg64 .fp = S - 32#64)
    (hlr : ef.readReg64 .lr = heapPl65.base + 52#64)
    (h19 : ef.readReg64 .x19 = vec)
    (h20 : ef.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8)) :
    heapU8FinishSaved s0.sp ef = heapU8FinishSavedConcrete S vec capacity := by
  have e2 : S - 96#64 + 8#64 = S - 88#64 := by bv_arith
  have e3 : S - 96#64 + 16#64 = S - 80#64 := by bv_arith
  have e4 : S - 96#64 + 24#64 = S - 72#64 := by bv_arith
  unfold heapU8FinishSaved heapU8FinishSavedConcrete
  rw [hsp, e2, e3, e4, hfp, hlr, h20, h19]

/-- **The resume half from the allocator's return to `grow_one`'s own `ret`.**

This is `heapVecU8_grow_resume` with the intermediate `finish_grow` entry state removed: the caller
supplies the allocator's return state (`s0`), the grow entry (`entry`), the single stack-pointer
relation `s0.sp = entry.sp - 96`, the four register values the return state carries, and the
growth-stability relation. The saved frame is written as `heapU8FinishSaved s0.sp ef` for *some*
`ef`, which `heapU8FinishSaved_of_regs` turns into the concrete cells the growth step's
postcondition already provides. -/
theorem heapVecU8_grow_resume_of_regs [RlpHeapPlaced] (entry ef s0 : State)
    (vec data oldData : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hspf : s0.sp = entry.sp - 96#64)
    (hfp : ef.readReg64 .fp = entry.sp - 32#64)
    (hlr : ef.readReg64 .lr = heapPl65.base + 52#64)
    (h19 : ef.readReg64 .x19 = vec)
    (h20 : ef.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hpc : s0.pc = heapPl66.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hx20 : s0.readReg64 .x20 = s0.sp + 40#64)
    (hcl : MultiPlacedLib.CodeLoaded alloyRlpHeapMultiLib heapMpl s0.mem)
    (hst : heapU8GrowStable entry ef) (hst2 : heapU8GrowStable ef s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion (s0.sp + 40#64) 24 ∗ heapU8FinishSaved s0.sp ef ∗
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (entry.sp - 64#64) 8 ∗ heapU8GrowSaved (entry.sp - 64#64) entry))
      (sepPost (fun sf =>
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (entry.sp - 64#64) 64 ∗ memRegion s0.sp 32)) := by
  have hsaved := heapU8FinishSaved_of_regs (s0 := s0) (ef := ef) (S := entry.sp) (vec := vec)
    (capacity := capacity) hspf hfp hlr h19 h20
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl65.base + 52#64) hcl
  have hf := heapVecU8_finish_realloc_ok ef s0 (s0.sp + 40#64) data (max (2 * capacity) 8)
    hne hpc hrun hsp hx0 hx19 hx20 hst2
  rw [hlr] at hf
  refine SepWP.bind_sepPost hf
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (entry.sp - 64#64) 8 ∗ heapU8GrowSaved (entry.sp - 64#64) entry)
    ?_ ?_
  · rw [hsaved]
    sep_entail
  · intro sf hpcm hrunm hm
    rcases hm with ⟨hspm, hcsm, hlrm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hsf : sf.sp = entry.sp - 64#64 := by
      rw [hspm, hspf]; bv_arith
    have hcell : s0.sp + 40#64 = sf.sp + 8#64 := by
      rw [hsf, hspf]; bv_arith
    have hspal : sf.spAligned = true := by
      unfold State.spAligned at *; rw [hspm]; bv_bits
    have h19sf : sf.readReg64 .x19 = vec := by
      have hp := hcsm
      unfold CalleeSavedPreserved at hp
      simp only [Reg.x19] at hp h19 ⊢
      exact hp.1.trans h19
    have h20sf : sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) := by
      have hp := hcsm
      unfold CalleeSavedPreserved at hp
      simp only [Reg.x20] at hp h20 ⊢
      exact hp.2.1.trans h20
    have hstablef : heapU8GrowStable entry sf :=
      heapU8GrowStable_trans hst (heapU8GrowStable_of_calleeSaved hcsm hprocm)
    apply MultiPlacedLib.sepWP_of_other_block (j := 65) (by decide) hclm
    refine SepWP.done_sepPost
      (heapVecU8_grow_return entry sf vec oldData data capacity (max (2 * capacity) 8)
        hpcm hrunm hspal h19sf h20sf hstablef)
      (F := memRegion s0.sp 32) ?_ ?_ ?_
    · rw [hcell, ← hsf]
      sep_entail
    · intro sf2 _ _ hf2
      rcases hf2 with ⟨hsp2, hcs2, hlr2, hproc2⟩
      exact ⟨by rw [hsp2, hsf]; bv_arith, hcs2, hlr2, hproc2⟩
    · rw [← hsf]
      sep_entail

/-- **The growth step over the multi-library program.**

`heapVecU8_grow_step_to_realloc` is stated over the rebased block-12 program because that is the form
the generated fetch lemmas fire on. The allocator call and `subroutine_ok` are stated over the
multi-library block program. This lemma carries the step across that difference, so it is the form
the chaining uses. -/
theorem heapVecU8_grow_step_block12 [RlpHeapPlaced] {h : HeapContext} (mpl : MultiPlacement)
    (value : UInt8) (rest : List UInt8) (p data : BitVec 64) (capacity : Nat)
    (s0 : State) (pfx : List (BitVec 8)) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hpos : 0 < capacity)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat)
    (hcl : MultiPlacedLib.CodeLoaded alloyRlpHeapMultiLib heapMpl s0.mem) :
    SepWP (MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 12) (heapMpl.base 52) s0
      (heapU8LoopLocals s0.sp p data capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 8064#64) 8064 ∗
        (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
          memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = sf.sp + 40#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock h.iface h.γ))).interp
            data (some (some (capacity, pfx))) ∗
          MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
          (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
          (s0.sp + 8#64) ↦₆₄ data ∗
          memRegion (s0.sp - 56#64) 24 ∗
          heapU8FinishSavedConcrete s0.sp s0.sp capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗
          heapU8GrowSaved (s0.sp - 64#64)
            (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC
              heapPl65.base) ∗
          heapU8GrowResidue s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            capacity rest.length p (heapU8Wire value ++ rest) ∗
          memRegion (s0.sp - 8064#64) 6944)) :=
  heapU8_sepWP_block12_of_rebase hcl
    (heapVecU8_grow_step_to_realloc mpl value rest p data capacity s0 pfx tp brkStart b ivs
      hcap hpos hb hpc hrun hsp hx8 hx21 hx24 hcl)

/-- **`finish_grow`'s saved frame is determined by the grow entry, not by a state.**

`heapU8FinishSavedConcrete S vec capacity` puts four constants at `S-96 … S-72`: `S - 32`,
`heapPl65.base + 52`, `max (2*capacity) 8` and `vec`. Those are exactly the four register values
`grow_one`'s prologue leaves in `fp`, `lr`, `x20` and `x19` before it calls `finish_grow`, and every
one of them is a function of the grow entry state and the capacity. So a composition that has
already run the prologue does not need to name the intermediate state at all: the state below has
the same four reads and the same callee-saved registers, so it can stand in wherever the resume half
asks for `finish_grow`'s entry state.

This is a definition, not an assumption: it writes exactly the four registers
`heapU8FinishSavedConcrete` names, on top of a state whose callee-saved registers and process state
are the ones the growth already established. -/
def heapU8SavedEntry [RlpHeapPlaced] (s : State) (capacity : Nat) : State :=
  (((s.writeReg64 .fp (s.sp - 32#64)).writeReg64 .lr (heapPl65.base + 52#64)).writeReg64 .x20
    (BitVec.ofNat 64 (max (2 * capacity) 8))).writeReg64 .x19 s.sp

theorem heapU8SavedEntry_fp [RlpHeapPlaced] (s : State) (capacity : Nat) :
    (heapU8SavedEntry s capacity).readReg64 .fp = s.sp - 32#64 := by
  simp [heapU8SavedEntry]

theorem heapU8SavedEntry_lr [RlpHeapPlaced] (s : State) (capacity : Nat) :
    (heapU8SavedEntry s capacity).readReg64 .lr = heapPl65.base + 52#64 := by
  simp [heapU8SavedEntry]

theorem heapU8SavedEntry_x20 [RlpHeapPlaced] (s : State) (capacity : Nat) :
    (heapU8SavedEntry s capacity).readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) := by
  simp [heapU8SavedEntry]

theorem heapU8SavedEntry_x19 [RlpHeapPlaced] (s : State) (capacity : Nat) :
    (heapU8SavedEntry s capacity).readReg64 .x19 = s.sp := by
  simp [heapU8SavedEntry]

theorem heapU8SavedEntry_sp [RlpHeapPlaced] (s : State) (capacity : Nat) :
    (heapU8SavedEntry s capacity).sp = s.sp := by
  simp [heapU8SavedEntry, State.writeReg64]

/-- A register the fabricated entry state does not write reads the same from it. The state is built
by four nested writes, so this is four applications of the write-other lemma, outermost first. -/
theorem heapU8SavedEntry_read_other [RlpHeapPlaced] (s : State) (capacity : Nat) (r : Reg)
    (h19 : r ≠ Reg.x19) (h20 : r ≠ Reg.x20) (hlr : r ≠ Reg.lr) (hfp : r ≠ Reg.fp) :
    (heapU8SavedEntry s capacity).readReg64 r = s.readReg64 r := by
  unfold heapU8SavedEntry
  rw [State.readReg64_writeReg64_ne _ _ _ _ h19,
    State.readReg64_writeReg64_ne _ _ _ _ h20,
    State.readReg64_writeReg64_ne _ _ _ _ hlr,
    State.readReg64_writeReg64_ne _ _ _ _ hfp]

/-- The fabricated entry state preserves every register `heapU8GrowStable` reads, so growth
stability holds between it and the state it was built from by construction. Only `fp`, `lr`, `x19`
and `x20` are written, and none of them occurs in `heapU8GrowStable`'s register list, so the state is
stable in both directions with the state it came from. -/
theorem heapU8SavedEntry_stable [RlpHeapPlaced] (s : State) (capacity : Nat) :
    heapU8GrowStable s (heapU8SavedEntry s capacity) := by
  unfold heapU8GrowStable MallocngProcPreserved
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | rfl
      | exact heapU8SavedEntry_read_other s capacity _ (by decide) (by decide) (by decide)
          (by decide)
      | simp [heapU8SavedEntry, State.writeReg64]

/-- **The saved frame, in the concrete form the growth step's postcondition already has.**

With `s0.sp` the allocator's return stack pointer (`S - 96`), the fabricated entry state's saved
frame is `heapU8FinishSavedConcrete S S capacity` — the same assertion the growth step leaves, at
the same four addresses. -/
theorem heapU8FinishSaved_savedEntry [RlpHeapPlaced] {s0 s : State} {capacity : Nat}
    (hsp : s0.sp = s.sp - 96#64) :
    heapU8FinishSaved s0.sp (heapU8SavedEntry s capacity) =
      heapU8FinishSavedConcrete s.sp s.sp capacity :=
  heapU8FinishSaved_of_regs (s0 := s0) (ef := heapU8SavedEntry s capacity) (S := s.sp)
    (vec := s.sp) (capacity := capacity) hsp (heapU8SavedEntry_fp s capacity)
    (heapU8SavedEntry_lr s capacity) (heapU8SavedEntry_x19 s capacity)
    (heapU8SavedEntry_x20 s capacity)

/-- Growth stability does not see the four registers `heapU8SavedEntry` rewrites, so replacing the
grow entry by the fabricated state changes nothing. This is what lets the chaining hand the resume
half `heapU8SavedEntry`'s stability facts while the growth step proved them about the real entry. -/
theorem heapU8GrowStable_savedEntry_iff [RlpHeapPlaced] (s r : State) (capacity : Nat) :
    heapU8GrowStable (heapU8SavedEntry s capacity) r ↔ heapU8GrowStable s r := by
  have h21 := heapU8SavedEntry_read_other s capacity Reg.x21 (by decide) (by decide) (by decide) (by decide)
  have h22 := heapU8SavedEntry_read_other s capacity Reg.x22 (by decide) (by decide) (by decide) (by decide)
  have h23 := heapU8SavedEntry_read_other s capacity Reg.x23 (by decide) (by decide) (by decide) (by decide)
  have h24 := heapU8SavedEntry_read_other s capacity Reg.x24 (by decide) (by decide) (by decide) (by decide)
  have h25 := heapU8SavedEntry_read_other s capacity Reg.x25 (by decide) (by decide) (by decide) (by decide)
  have h26 := heapU8SavedEntry_read_other s capacity Reg.x26 (by decide) (by decide) (by decide) (by decide)
  have h27 := heapU8SavedEntry_read_other s capacity Reg.x27 (by decide) (by decide) (by decide) (by decide)
  have h28 := heapU8SavedEntry_read_other s capacity Reg.x28 (by decide) (by decide) (by decide) (by decide)
  have hv : calleeSavedVRegs (heapU8SavedEntry s capacity) = calleeSavedVRegs s := by
    simp [heapU8SavedEntry, State.writeReg64]
  unfold heapU8GrowStable MallocngProcPreserved
  constructor
  · intro h
    rw [h21, h22, h23, h24, h25, h26, h27, h28, hv] at h
    exact h
  · intro h
    rw [h21, h22, h23, h24, h25, h26, h27, h28, hv]
    exact h

/-- **A `SepWP` over the rebased block-66 program is a `SepWP` over block 66's own program.**

Same argument as the block-12 form: both are hook-free and share the standard supervisor, so a
`SepWP` proved for the rebased form (the shape the generated fetch lemmas produce) is a `SepWP` for
the multi-library block program the composition runs in. -/
theorem heapPC66_svc_eq [RlpHeapPlaced] : heapPC66.svc = Syscall.standard := rfl

theorem heapU8_sepWP_block66_of_rebase [RlpHeapPlaced] {target : BitVec 64} {s : State}
    {Pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (hcl : MultiPlacedLib.CodeLoaded alloyRlpHeapMultiLib heapMpl s.mem)
    (h : SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) target s Pre post oom) :
    SepWP (MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 66) target s Pre post oom :=
  SepWP.of_sameHooks
    (P := MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 66)
    (Q := heapPC66.rebase heapPl66.base (fun _ => none))
    (fun pc => (PlacedLib.externAt?_program_rebase_none heapLib66 heapPl66 heapPl66.base pc).trans
      (MultiPlacedLib.externAt?_blockProgram_none alloyRlpHeapMultiLib heapMpl 66 pc).symm)
    heapPC66_svc_eq (hcl 66 (by decide)) h

/-! ### The resume and the allocator call, in the decoder's own program

`heapVecU8_grow_resume_of_regs` and `heapVecU8_realloc_call` are each proved over the program that
contains the code they run: the resume over `heapPC66.rebase heapPl66.base` (block 66's own placed
program, which is where its first instructions live) and the allocator call over
`alloyRlpHeapMultiLib.blockProgram heapMpl 12`.

A `SepWP` is program-generic up to `externAt?` and `svc` — the run itself steps through memory, and
the library's `CodeLoaded` puts every block's code there. So both statements agree with block 12's
program, which is the program the growth step and the push are stated over and therefore the
program the chaining runs in. The two transports below record that, so the composition can stay in
one program instead of tracking block indices. -/

/-- The resume half, transported onto block 12's program. -/
theorem heapVecU8_grow_resume_block12 [RlpHeapPlaced] (entry ef s0 : State)
    (vec data oldData : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hspf : s0.sp = entry.sp - 96#64)
    (hfp : ef.readReg64 .fp = entry.sp - 32#64)
    (hlr : ef.readReg64 .lr = heapPl65.base + 52#64)
    (h19 : ef.readReg64 .x19 = vec)
    (h20 : ef.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hpc : s0.pc = heapPl66.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hx20 : s0.readReg64 .x20 = s0.sp + 40#64)
    (hlr12 : entry.readReg64 .lr = heapPl12.base + 348#64)
    (hcl : MultiPlacedLib.CodeLoaded alloyRlpHeapMultiLib heapMpl s0.mem)
    (hst : heapU8GrowStable entry ef) (hst2 : heapU8GrowStable ef s0) :
    SepWP (MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 12)
      (heapPl12.base + 348#64) s0
      (memRegion (s0.sp + 40#64) 24 ∗ heapU8FinishSaved s0.sp ef ∗
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (entry.sp - 64#64) 8 ∗ heapU8GrowSaved (entry.sp - 64#64) entry))
      (sepPost (fun sf =>
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = heapPl12.base + 348#64 ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (entry.sp - 64#64) 64 ∗ memRegion s0.sp 32)) := by
  exact hlr12 ▸ (MultiPlacedLib.sepWP_of_other_block (i := 12) (j := 66) (by decide) hcl
    (heapVecU8_grow_resume_of_regs entry ef s0 vec data oldData capacity hne hspf hfp hlr h19
      h20 hpc hrun hsp hx0 hx19 hx20 hcl hst hst2))

/-- **The stock `realloc` call, over the decoder's own block-12 program.**

`heapVecU8_realloc_call` is already stated over block 12's program, so it needs no transport; it is
restated here only for the composition, with `heapAllocIface` unfolded to `mallocngIface` so the
call site and the interface facts line up. -/
theorem heapVecU8_realloc_call_block12 [RlpHeapPlaced]
    (hAlloc : AllocatorContract heapAllocIface heapMpl) (γ : GhostName)
    (p newSize : BitVec 64) (sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (ret_pc : BitVec 64) (ok : Bool)
    (hok : ok = decide (newSize.toNat ≤ MallocngMaxAllocSize))
    (hwf : ∀ (sz : Nat) (pfx : List (BitVec 8)), oldBlk = some (sz, pfx) →
      heapOldBlockWf heapAllocIface γ p sz pfx)
    (s0 : State) (hpc : s0.pc = heapPl52.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = newSize)
    (hsparg : s0.sp = sp) (hlr : s0.readReg64 .lr = ret_pc)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (MultiPlacedLib.blockProgram alloyRlpHeapMultiLib heapMpl 12) ret_pc s0
      ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
          p (some oldBlk) ∗
        MallocngEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart b ivs0 s0 ∗
        stackFrameAt sp mallocngStackBytes)
      (sepPostState
        (fun sf => sf.pc = ret_pc ∧ sf.status = .Running ∧ sf.sp = s0.sp ∧
          CalleeSavedPreserved s0 sf)
        (fun sf =>
        ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
            p (if ok then none else some oldBlk) ∗
          (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ)).interp
            (sf.readReg64 .x0)
            (if ok then some (newSize.toNat, ((oldBlk.map Prod.snd).getD []).take newSize.toNat)
              else none) ∗
          MallocngPostEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart
            (mallocngReallocBudget ok oldBlk newSize.toNat b) ivs0 s0 sf ∗
          stackFrameAt sp mallocngStackBytes)))
      (fun sf => ⌜MallocngOomCond Syscall.standard
        (if ok then newSize.toNat + MaxAlignedAllocAlign else 0) b.peakCount s0 sf⌝) :=
  heapVecU8GrowChain_realloc_call hAlloc γ p newSize sp oldBlk tp brkStart b ivs0 ret_pc ok hok hwf s0
    hpc hrun hsp hx0 hx1 hsparg hlr hcl

end CaseStudies.AlloyRlp.Proofs
