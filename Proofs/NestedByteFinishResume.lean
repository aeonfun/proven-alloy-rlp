module

public import CaseStudies.AlloyRlp.Proofs.NestedByteAllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-! ## `finish_grow` after the allocation call returns

`HeapVecU8AllocRequests` carries both allocation requests (first allocation through the real
compiler marker, and growth through the System shim) all the way to the *stock musl entry*:
`nestedMpl.base 22` for `malloc`, `nestedMpl.base 30` for `realloc`. What the decoder still lacked was
the other half of that call: the actual instructions of `finish_grow` that run once the allocator
returns.

Block 66 resumes at `+0x2c` (`cbnz x0, +0x8c`) after the `realloc` call and at `+0x64`
(`cbnz x0, +0x8c`) after the `malloc` call. Both are closed here:

* `nestedByte_finish_realloc_ok` / `nestedByte_finish_alloc_ok`: the allocator returned a pointer, so
  the block writes the `Ok(data, capacity)` triple at the caller's result object, restores
  `x19`/`x20`/`fp`/`lr`, pops its 32-byte frame and returns to `lr`;
* `nestedByte_finish_realloc_fail` / `nestedByte_finish_alloc_fail`: the allocator returned null, so
  the block writes the `Err(capacity)` triple, restores the same frame and returns to `lr`.

Neither statement assumes the allocation succeeds: which applies is decided by the allocator's
returned value, exactly as in the machine code. The stock entry contracts stay the open obligation
they were. -/

/-- The successful `finish_grow` epilogue, reached from the `realloc` call's `cbnz x0` at `+0x2c`
(`+0x8c` writes `[out] = 0`, `[out+8] = data`, `[out+16] = capacity`). -/
theorem nestedByte_finish_realloc_ok [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedBytePl42.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) := by
  have hbeq : (data == 0#64) = false := beq_false_of_ne hne
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- The null-return `finish_grow` epilogue at `+0x68`, reached from the `realloc` call's fall
through (`cbnz x0` not taken, then `b +0x68`). The result object records the error tag and the
requested capacity; the old buffer is untouched. -/
theorem nestedByte_finish_realloc_fail [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (capacity : Nat)
    (hpc : s0.pc = nestedBytePl42.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = 0#64)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 1#64) ∗ ((out + 8#64) ↦₆₄ 1#64) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) := by
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- The successful `finish_grow` epilogue, reached from the first-allocation `malloc` call's
`cbnz x0` at `+0x64`. `nestedByte_finish_alloc_request` leaves `lr = nestedBytePl42.base + 100`, which is
exactly this cutpoint. -/
theorem nestedByte_finish_alloc_ok [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedBytePl42.base + 100#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) := by
  have hbeq : (data == 0#64) = false := beq_false_of_ne hne
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- The null-return `finish_grow` epilogue, reached from the first-allocation `malloc` call's fall
through at `+0x64`. -/
theorem nestedByte_finish_alloc_fail [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (capacity : Nat)
    (hpc : s0.pc = nestedBytePl42.base + 100#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = 0#64)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 1#64) ∗ ((out + 8#64) ↦₆₄ 1#64) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) := by
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-! ## The allocation-failure branch of `grow_one`

`grow_one` reads `finish_grow`'s result tag from `[sp, #8]` and, when it is `1` (the error tag),
branches to `+0x58`, loads the error pair and calls `handle_alloc_error`. `heapCallSpec` forbids
panics, so an unrestricted proof has to show that branch is never taken, which is exactly the
"allocation never returns null" content of the resource hypothesis.

The lemma below stops at that call site instead of assuming anything about it, so the obligation is
localized rather than hidden: everything upstream of the panic handler is proved here, and what
remains is the argument that stock `malloc`/`realloc` do not return null under `HeapResourcesFit`. -/
theorem nestedByte_grow_fail_branch [RlpTierCHeapPlaced] (s0 : State)
    (vec : BitVec 64) (newCapacity : Nat)
    (hpc : s0.pc = nestedBytePl41.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity) :
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (nestedBytePl41.base + 88#64) s0
      ((s0.sp + 8#64) ↦₆₄ 1#64)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 1#64 ∧ sf.readReg64 .x19 = vec ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 newCapacity ∧ sf.sp = s0.sp ∧
          MallocngProcPreserved s0 sf) ((s0.sp + 8#64) ↦₆₄ 1#64)) := by
  simp only [Reg.x19, Reg.x20] at hx19 hx20
  wp_steps
  unfold MallocngProcPreserved
  wp_done

/-! ## Where the growth path writes

`heapCallSpec` reserves `memRegion (m.sp - 8192) 8192` for the decoder and lets the decoder use it
freely. The decoder's own 128-byte frame occupies the **top** of that region (`[m.sp - 128, m.sp)`,
as `heap_stack_finish` splits it), leaving 8064 bytes below it.

`grow_one` is called with the decoder's stack pointer `S = m.sp - 128`, so its prologue's
`sub sp, sp, #0x40` puts its frame at `[S - 64, S)`, and `finish_grow`'s
`stp x29, x30, [sp, #-32]!` puts a further 32 bytes at `[S - 96, S - 64)`. Both are inside the
reserved region: the growth path needs 96 of the 8064 spare bytes, and no stack outside the
reviewed scratch region at all. That is what lets the allocating path be proved against the
unchanged contract instead of needing an extra stack premise. -/

/-- `grow_one`'s prologue saves `fp`, `lr`, `x20`, `x19` in a 64-byte frame. -/
def nestedByteGrowSaveBytes : Nat := 64

/-- `finish_grow`'s prologue saves `fp`, `lr`, `x20`, `x19` in a 32-byte frame. -/
def nestedByteFinishSaveBytes : Nat := 32

/-- `grow_one`'s frame is 64 bytes and `finish_grow`'s is 32, matching the two `sub sp` / `stp`
prologues the disassembly shows. -/
theorem nestedByte_growth_frames_size :
    (nestedByteGrowSaveBytes : Nat) = 64 ∧ (nestedByteFinishSaveBytes : Nat) = 32 :=
  ⟨rfl, rfl⟩

/-- The reviewed 8192-byte scratch region splits into the 7968 bytes left for anything else, the
96 bytes the growth path uses, and the decoder's own 128-byte frame at the top. -/
theorem nestedByte_scratch_split_growth (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 7968 ∗
        memRegion (sp - 224#64) 96 ∗ memRegion (sp - 128#64) 128 := by
  have hbase : sp - BitVec.ofNat 64 (7968 + 224) =
      sp - BitVec.ofNat 64 heapScratchBytes := by
    rw [show 7968 + 224 = heapScratchBytes by decide]
  have h1 : sp - BitVec.ofNat 64 heapScratchBytes + 7968#64 = sp - 224#64 := by
    bv_arith
  have h2 : sp - 224#64 + 96#64 = sp - 128#64 := by bv_arith
  rw [show heapScratchBytes = 7968 + 224 by decide, hbase,
    memRegion_split (sp - BitVec.ofNat 64 heapScratchBytes) 7968 224 (by decide), h1,
    show (224 : Nat) = 96 + 128 by decide,
    memRegion_split (sp - 224#64) 96 128 (by decide), h2]

/-- The four words `finish_grow` saves, expressed concretely for a `grow_one` entry state.

`grow_one` sets `fp = sp + 0x20` and calls `finish_grow` with `x0` pointing at its own result
object (`grow_one + 8`), `x19 = vec` and `x20 = max (2 * capacity) 8`. `finish_grow`'s `bl` sits at
`grow_one + 0x30`, so the `lr` it saves is `grow_one + 0x34`, i.e. `grow_one`'s own resume
address. -/
def nestedByteFinishSavedConcrete [RlpTierCHeapPlaced] (sp vec : BitVec 64) (capacity : Nat) : SepProp :=
  ((sp - 96#64) ↦₆₄ (sp - 32#64)) ∗
    ((sp - 88#64) ↦₆₄ (nestedBytePl41.base + 52#64)) ∗
    ((sp - 80#64) ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗
    ((sp - 72#64) ↦₆₄ vec)

/-- `nestedByteFinishSavedConcrete` is `finish_grow`'s own save area for any state whose registers are
the ones `grow_one` leaves behind: `sp = S - 64`, `fp = S - 32`, `lr` its own resume address,
`x19 = vec`, `x20` the new capacity. Its four cells are therefore at `S - 96` to `S - 72`, the
`finish_grow` frame carved out by `nestedByte_scratch_split_growth`. -/
theorem nestedByteFinishSaved_concrete [RlpTierCHeapPlaced] {sm : State} {sp vec : BitVec 64}
    {capacity : Nat}
    (hsp : sm.sp = sp - 64#64) (hfp : sm.readReg64 .fp = sp - 32#64)
    (hlr : sm.readReg64 .lr = nestedBytePl41.base + 52#64)
    (h19 : sm.readReg64 .x19 = vec)
    (h20 : sm.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8)) :
    nestedByteFinishSaved (sm.sp - 32#64) sm = nestedByteFinishSavedConcrete sp vec capacity := by
  have e1 : sm.sp - 32#64 = sp - 96#64 := by rw [hsp]; bv_arith
  have e2 : sp - 96#64 + 8#64 = sp - 88#64 := by bv_arith
  have e3 : sp - 96#64 + 16#64 = sp - 80#64 := by bv_arith
  have e4 : sp - 96#64 + 24#64 = sp - 72#64 := by bv_arith
  unfold nestedByteFinishSaved nestedByteFinishSavedConcrete
  rw [e1, e2, e3, e4, hfp, hlr, h20, h19]

/-- **`grow_one` entry to the stock `realloc` entry, in one step.**

This composes `nestedByte_grow_enter` (prologue, capacity selection, `bl finish_grow`) with
`nestedByte_finish_to_realloc` (`finish_grow`'s prologue, capacity clamp, `cbz x1`, and the System
shim's tail call), so a single statement covers every instruction from `grow_one`'s entry to the
real stock musl `realloc`.

The only premise beyond `grow_one`'s own contract is `memRegion (s0.sp - 96#64) 32`: the 32 bytes
`finish_grow` uses for its frame. `nestedByte_scratch_split_growth` shows the reviewed 8192-byte
scratch region provides them (they are the top of its 7968 free bytes), so this is a statement
about how much scratch the growth path consumes, not an assumption about the allocator.

The state at the cutpoint is exactly the AAPCS entry state for `realloc`: `x0` the old data
pointer, `x1` the new byte request `max (2 * capacity) 8`, `lr` `finish_grow`'s resume address,
and `grow_one`'s own saved registers still live in its frame. -/
theorem nestedByte_grow_to_realloc [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat)
    (hcap : capacity < 2^62) (hpos : 0 < capacity)
    (hpc : s0.pc = nestedBytePl41.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (nestedMpl.base 30) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = nestedBytePl42.base + 44#64 ∧ nestedByteGrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 56#64) 24 ∗ nestedByteFinishSavedConcrete s0.sp vec capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)) := by
  have hnewpos : 0 < max (2 * capacity) 8 := by omega
  have hnewcap : max (2 * capacity) 8 < 2^63 := by omega
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    have h1 : s0.sp - 64#64 + 8#64 = s0.sp - 56#64 := by bv_arith
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide), h1]
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base) hcl
  refine SepWP.bind_sepPost
    (nestedByte_grow_enter s0 vec data capacity hcap hpc hrun hsp hx0)
    (F := memRegion (s0.sp - 96#64) 32) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *; rw [hspm]; bv_bits
  have harg0 : sm.readReg64 .x0 = s0.sp - 56#64 := h0m.trans (by bv_arith)
  have hconcrete := nestedByteFinishSaved_concrete (sm := sm) (sp := s0.sp) (vec := vec)
    (capacity := capacity) hspm hfpm hlrm h19m h20m
  apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
  refine SepWP.done_sepPost
    (nestedByte_finish_to_realloc sm (s0.sp - 56#64) data capacity
      (max (2 * capacity) 8) hpos (by omega) hnewpos hnewcap
      hpcm hrunm hspal hclm harg0 h1m h2m h3m)
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
      memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)
    ?_ ?_ ?_
  · rw [hsplit]
    simp only [hspm]
    sep_frame
  · intro sf _ _ hf
    rcases hf with ⟨hspf, _hfpf, hlrf, h0f, h1f, h19f, h20f, hstablef⟩
    have hsp96 : sf.sp = s0.sp - 96#64 := by
      rw [hspf, hspm]; bv_arith
    exact ⟨hsp96, h0f, h1f, h19f, h20f, hlrf,
      nestedByteGrowStable_trans hstablem hstablef⟩
  · rw [hconcrete]
    sep_entail

/-- **`grow_one` entry to the stock `malloc` entry, in one step.**

The first-allocation twin of `nestedByte_grow_to_realloc`: with the old capacity zero,
`finish_grow`'s `cbz x1` takes the allocation branch, so the same single composition runs from
`grow_one`'s entry through the compiler marker and System shim to the real stock musl `malloc`.

The new byte request is `max (2 * 0) 8 = 8`, the `RawVec` minimum, and the same 32 bytes of
`finish_grow` frame are the only scratch required beyond `grow_one`'s own contract. -/
theorem nestedByte_grow_to_malloc [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat)
    (hcap : capacity < 2^62) (hzero : capacity = 0)
    (hpc : s0.pc = nestedBytePl41.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedBytePC41.rebase nestedBytePl41.base (fun _ => none)) (nestedMpl.base 22) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = nestedBytePl42.base + 100#64 ∧ nestedByteGrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 56#64) 24 ∗ nestedByteFinishSavedConcrete s0.sp vec capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)) := by
  have hnewpos : 0 < max (2 * capacity) 8 := by omega
  have hnewcap : max (2 * capacity) 8 < 2^63 := by omega
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    have h1 : s0.sp - 64#64 + 8#64 = s0.sp - 56#64 := by bv_arith
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide), h1]
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base) hcl
  refine SepWP.bind_sepPost
    (nestedByte_grow_enter s0 vec data capacity hcap hpc hrun hsp hx0)
    (F := memRegion (s0.sp - 96#64) 32) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *; rw [hspm]; bv_bits
  have harg0 : sm.readReg64 .x0 = s0.sp - 56#64 := h0m.trans (by bv_arith)
  have harg1 : sm.readReg64 .x1 = 0#64 := by rw [h1m, hzero]
  have hconcrete := nestedByteFinishSaved_concrete (sm := sm) (sp := s0.sp) (vec := vec)
    (capacity := capacity) hspm hfpm hlrm h19m h20m
  apply MultiPlacedLib.sepWP_of_other_block (j := 42) (by decide) hclm
  refine SepWP.done_sepPost
    (nestedByte_finish_to_malloc sm (s0.sp - 56#64) (max (2 * capacity) 8)
      hnewpos hnewcap hpcm hrunm hspal hclm harg0 harg1 h3m)
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
      memRegion (s0.sp - 64#64) 8 ∗ nestedByteGrowSaved (s0.sp - 64#64) s0)
    ?_ ?_ ?_
  · rw [hsplit]
    simp only [hspm]
    sep_frame
  · intro sf _ _ hf
    rcases hf with ⟨hspf, _hfpf, hlrf, h0f, h19f, h20f, hstablef⟩
    have hsp96 : sf.sp = s0.sp - 96#64 := by
      rw [hspf, hspm]; bv_arith
    exact ⟨hsp96, h0f, h19f, h20f, hlrf, nestedByteGrowStable_trans hstablem hstablef⟩
  · rw [hconcrete]
    sep_entail

/-- The growth path's 96 bytes of scratch, named by frame: `finish_grow`'s 32 bytes occupy
`[S-96, S-64)` and `grow_one`'s 64 bytes occupy `[S-64, S)`, where `S` is the stack pointer
`grow_one` was entered with (the decoder's own frame top). Because both callees pop their own
frames, the same bytes come back as one contiguous region, so a composition can hand the pair over
as a single `memRegion`. -/
theorem nestedByte_growth_scratch_frames (S : BitVec 64) :
    memRegion (S - 96#64) 96 =
      memRegion (S - 96#64) 32 ∗ memRegion (S - 64#64) 64 := by
  have h : S - 96#64 + 32#64 = S - 64#64 := by bv_arith
  rw [show (96 : Nat) = 32 + 64 by decide,
    memRegion_split (S - 96#64) 32 64 (by decide), h]

/-- The two frames land where the disassembly puts them: `finish_grow`'s saved
`fp`/`lr`/`x20`/`x19` at `S-96..S-72` (consecutive words), which is exactly the layout
`nestedByteFinishSavedConcrete` names. -/
theorem nestedByte_finish_saved_layout (S : BitVec 64) :
    (S - 96#64) + 8#64 = S - 88#64 ∧
      (S - 88#64) + 8#64 = S - 80#64 ∧
      (S - 80#64) + 8#64 = S - 72#64 ∧
      (S - 72#64) + 8#64 = S - 64#64 := by
  refine ⟨by bv_arith, by bv_arith, by bv_arith, by bv_arith⟩

/-- `grow_one`'s own save area covers the top of its 64-byte frame: its four `stp` slots are
`S-32..S`, and the 24-byte result object `finish_grow` writes is `S-56..S-32`, leaving
`S-64..S-56` as the frame's first word. -/
theorem nestedByte_grow_saved_layout (S : BitVec 64) :
    (S + 32#64) + 8#64 = S + 40#64 ∧
      (S + 40#64) + 8#64 = S + 48#64 ∧
      (S + 48#64) + 8#64 = S + 56#64 ∧
      (S + 56#64) + 8#64 = S + 64#64 := by
  refine ⟨by bv_arith, by bv_arith, by bv_arith, by bv_arith⟩

/-- **The growth path's frames come out of the reviewed contract, not out of an extra premise.**

`heapCallSpec` reserves `memRegion (m.sp - 8192) 8192` and splits off the decoder's own 128-byte
frame at the top, leaving 8064 bytes. The decoder calls `grow_one` with `S = m.sp - 128`, so the
growth path's 96 bytes (`finish_grow`'s 32 at `[S-96, S-64)` plus `grow_one`'s 64 at `[S-64, S)`)
are the top 96 of those 8064. This theorem carries the scratch region all the way down to the two
frames the two `finish_grow` compositions and `grow_one`'s own contract ask for, so a caller
holding nothing but the reviewed contract can supply them. -/
theorem nestedByte_scratch_to_growth_frames (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 7968 ∗
        memRegion ((sp - 128#64) - 96#64) 32 ∗ memRegion ((sp - 128#64) - 64#64) 64 ∗
        memRegion (sp - 128#64) 128 := by
  rw [nestedByte_scratch_split_growth sp]
  have hr : sp - 224#64 = (sp - 128#64) - 96#64 := by bv_arith
  rw [hr, nestedByte_growth_scratch_frames (sp - 128#64), sepConj_assoc]

/-- **The growth step's post-allocation half, in one `SepWP`.**

`nestedByte_grow_to_realloc` stops at the stock `realloc` entry. This statement picks the growth
back up where the allocator returns, at `finish_grow`'s resume `+0x2c` (`+44`) with the pointer in
`x0`, and runs everything through to `grow_one`'s own `ret`: `finish_grow`'s success epilogue writes
the `Ok(data, newCapacity)` triple at `grow_one`'s result object and pops its 32-byte frame, then
`grow_one +52` reloads the tag, data pointer and capacity, stores the new pair into the `RawVec`'s
two cells, restores its callee-saved registers and pops its 64-byte frame.

`ef` is `finish_grow`'s entry state (what `nestedByte_grow_enter` leaves behind) and `entry` is
`grow_one`'s; `hsaved` puts the saved-frame cells at the same addresses the caller's contract names,
so this composes directly with `nestedByte_grow_to_realloc`'s post. The premise set is exactly the
post-allocation register state plus the two stability facts, and no allocator postcondition. -/
theorem nestedByte_grow_resume [RlpTierCHeapPlaced] (entry ef s0 : State)
    (vec data oldData : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hspf : s0.sp = ef.sp - 32#64) (hspg : ef.sp = entry.sp - 64#64)
    (hfp : ef.readReg64 .fp = entry.sp - 32#64)
    (hlr : ef.readReg64 .lr = nestedBytePl41.base + 52#64)
    (h19 : ef.readReg64 .x19 = vec)
    (h20 : ef.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hpc : s0.pc = nestedBytePl42.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hx20 : s0.readReg64 .x20 = s0.sp + 40#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hst : nestedByteGrowStable entry ef) (hst2 : nestedByteGrowStable ef s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion (s0.sp + 40#64) 24 ∗ nestedByteFinishSavedConcrete entry.sp vec capacity ∗
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (entry.sp - 64#64) 8 ∗ nestedByteGrowSaved (entry.sp - 64#64) entry))
      (sepPost (fun sf =>
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (entry.sp - 64#64) 64 ∗ memRegion s0.sp 32)) := by
  have hs : s0.sp = entry.sp - 96#64 := by rw [hspf, hspg]; bv_arith
  have hsaved : nestedByteFinishSaved s0.sp ef = nestedByteFinishSavedConcrete entry.sp vec capacity := by
    have e2 : entry.sp - 96#64 + 8#64 = entry.sp - 88#64 := by bv_arith
    have e3 : entry.sp - 96#64 + 16#64 = entry.sp - 80#64 := by bv_arith
    have e4 : entry.sp - 96#64 + 24#64 = entry.sp - 72#64 := by bv_arith
    unfold nestedByteFinishSaved nestedByteFinishSavedConcrete
    rw [hs, e2, e3, e4, hfp, hlr, h20, h19]
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base + 52#64) hcl
  have hf := nestedByte_finish_realloc_ok ef s0 (s0.sp + 40#64) data (max (2 * capacity) 8)
    hne hpc hrun hsp hx0 hx19 hx20 hst2
  rw [hlr] at hf
  refine SepWP.bind_sepPost hf
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (entry.sp - 64#64) 8 ∗ nestedByteGrowSaved (entry.sp - 64#64) entry)
    ?_ ?_
  · rw [hsaved]
    sep_entail
  · intro sf hpcm hrunm hm
    rcases hm with ⟨hspm, hcsm, hlrm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hsf : sf.sp = entry.sp - 64#64 := by
      rw [hspm, hspf, hspg]; bv_arith
    have hcell : s0.sp + 40#64 = sf.sp + 8#64 := by
      rw [hsf, hspf, hspg]; bv_arith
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
    have hstablef : nestedByteGrowStable entry sf :=
      nestedByteGrowStable_trans hst (nestedByteGrowStable_of_calleeSaved hcsm hprocm)
    apply MultiPlacedLib.sepWP_of_other_block (j := 41) (by decide) hclm
    refine SepWP.done_sepPost
      (nestedByte_grow_return entry sf vec oldData data capacity (max (2 * capacity) 8)
        hpcm hrunm hspal h19sf h20sf hstablef)
      (F := memRegion s0.sp 32) ?_ ?_ ?_
    · rw [hcell, ← hsf]
      sep_entail
    · intro sf2 _ _ hf
      rcases hf with ⟨hsp2, hcs2, hlr2, hproc2⟩
      exact ⟨by rw [hsp2, hsf]; bv_arith, hcs2, hlr2, hproc2⟩
    · rw [← hsf]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
