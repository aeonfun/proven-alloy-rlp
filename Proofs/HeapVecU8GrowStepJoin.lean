module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowJoin
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-! ## The decoder's growth step up to the stock allocator entry

`heapVecU8_item_grow` decodes one canonical item without writing past a full buffer and stops at the
decoder's `bl grow_one` at `+340`; `heapVecU8_growCall_to_realloc` carries that call through
`grow_one` and `finish_grow` to the real stock musl `realloc` entry. Both are proved, and this module
chains them.

The result is stated with the reviewed `realloc` entry precondition already assembled, so the one
call that remains is the allocator's own body:

* the current buffer's ownership triple (`Block ∗ prefix ∗ spare`) is presented as the contract's
  `CondOwn (OptOwn (MallocngInitBlock …))` argument at `some (capacity, prefix)`, via
  `heap_block_condOwn` — an equality, so nothing is invented;
* the allocator's `stackFrameAt (sp - 96) mallocngStackBytes` comes out of the reviewed 8192-byte
  scratch region by `heapU8_loop_scratch_frames`, expressed at the loop's own `sp`;
* the register state is exactly what the contract's `c_arg`/`c_arg`/`c_env` clauses read: `x0` the
  old data pointer, `x1 = max (2 * capacity) 8`, `sp` the allocator's frame top.

No premise beyond `heapVecU8_item_grow`'s and `heapVecU8_growCall_to_realloc`'s enters, and neither
of those takes anything about the allocator. -/

/-- The loop's locals split into the `RawVec` pair `grow_one` is handed and the three remaining
locals, which are exactly the first three cells of `heapU8GrowResidue`. This is the shape the
growth call's contract is stated in, so the composition matches without a re-derivation. -/
theorem heapU8LoopLocals_split (sp cursor data : BitVec 64) (capacity length remaining : Nat)
    (p : BitVec 64) (rest : List UInt8) :
    heapU8LoopLocals sp cursor data capacity length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        heapU8GrowResidue sp cursor length remaining p rest := by
  unfold heapU8LoopLocals heapU8GrowResidue
  sep_entail

/-- **The two growth compositions save the same registers.**

`heapVecU8_growCall_to_realloc` states the words `grow_one` will save as the call-setup state's own
registers, and that state is built from whichever state issued the `bl`. `heapU8ItemStable` fixes
`fp`, `lr`, `x19` and `x20` across the item decode, so those four words are the same whether the
setup starts from the loop state or from the state the item decode left. -/
theorem heapU8GrowSaved_callSetup_congr {s0 sm : State} {slot arg entry pc : BitVec 64}
    (h : heapU8ItemStable s0 sm) :
    heapU8GrowSaved slot (((sm.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) =
      heapU8GrowSaved slot (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) := by
  unfold heapU8ItemStable at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  have hfp : ∀ s : State,
      (((s.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 .fp = s.readReg64 .fp := by
    intro s
    simp [Arm64.State.readReg64_writeReg64, Arm64.State.readReg64_setPC, Reg.x0, Reg.fp, Reg.lr]
  have hlr : ∀ s : State,
      (((s.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 .lr = entry := by
    intro s
    simp [Arm64.State.readReg64_writeReg64, Arm64.State.readReg64_setPC, Reg.x0, Reg.lr]
  have h19 : ∀ s : State,
      (((s.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 .x19 = s.readReg64 .x19 := by
    intro s
    simp [Arm64.State.readReg64_writeReg64, Arm64.State.readReg64_setPC, Reg.x0, Reg.x19, Reg.lr]
  have h20 : ∀ s : State,
      (((s.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc).readReg64 .x20 = s.readReg64 .x20 := by
    intro s
    simp [Arm64.State.readReg64_writeReg64, Arm64.State.readReg64_setPC, Reg.x0, Reg.x20, Reg.lr]
  unfold heapU8GrowSaved
  simp only [hfp, hlr, h20, h19, a13, a6, a5]

/-- **Item stability is growth stability, given the two registers the loop also maintains.**

`heapU8ItemStable` records every callee-saved register, the callee-saved vector registers and the
non-allocator process state, but omits `x21` (the current length) and `x24` (the item just loaded),
which the decoder keeps in those two registers across the loop body rather than saving. Those two
are part of the loop invariant at `+380`, so with them `heapU8ItemStable` yields
`heapU8GrowStable`, which is what the growth compositions thread. -/
theorem heapU8GrowStable_of_itemStable {s0 sf : State}
    (h : heapU8ItemStable s0 sf)
    (h21 : sf.readReg64 .x21 = s0.readReg64 .x21)
    (h24 : sf.readReg64 .x24 = s0.readReg64 .x24) :
    heapU8GrowStable s0 sf := by
  unfold heapU8ItemStable at h
  unfold heapU8GrowStable
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  exact ⟨h21, a7, a8, h24, a9, a10, a11, a12, a15, a16⟩

/-- **The reviewed `realloc` entry precondition, assembled from the loop's own resources.**

Starting from the loop's resources at a full buffer — its five locals, the read-only input, the
reviewed 8192-byte scratch region, the buffer's ownership triple and the allocator environment — this
is one entailment to exactly the assertions `allocatorReallocSpec` asks for, plus the caller's
residue.

`heapU8_loop_scratch_frames` supplies the allocator's frame and leaves the 6944 spare bytes with the
two growth frames; `heap_block_condOwn` turns the ownership triple into the contract's `c_arg`
assertion at `some (capacity, prefix)`. Nothing here is a new hypothesis: the block token is the one
the decoding loop holds, and the scratch bytes are the ones the reviewed contract already grants. -/
theorem heapU8_growth_realloc_entry (h : HeapContext) (mpl : MultiPlacement)
    (sp cursor data p : BitVec 64) (capacity remaining : Nat) (rest : List UInt8)
    (pfx : List (BitVec 8)) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State) :
    (heapU8LoopLocals sp cursor data capacity capacity remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (sp - 8064#64) 8064 ∗
        (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
          memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0) ⊢
      ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock h.iface h.γ))).interp
          data (some (some (capacity, pfx))) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 ∗
        stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        ((sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((sp + 8#64) ↦₆₄ data ∗
            heapU8GrowResidue sp cursor capacity remaining p rest) ∗
          memRegion (sp - 8064#64) 6944 ∗
          memRegion (sp - 96#64) 32 ∗ memRegion (sp - 64#64) 64)) := by
  rw [heap_block_condOwn]
  rw [heapU8_loop_scratch_frames sp]
  unfold heapU8LoopLocals heapU8GrowResidue
  sep_entail

/-- **The decoder's full-buffer growth step, to the stock `realloc` entry.**

This is the whole growth step that precedes the allocator call, as one `SepWP`: from the loop head at
`+380` with a full buffer (`length = capacity`) and one canonical item still to write, through the
item decode and the checked absence of a bound violation, the `bl grow_one` at `+340`, `grow_one`'s
prologue and capacity selection, and `finish_grow`'s clamp and `cbz x1`, to the real stock musl
`realloc` at `heapMpl.base 52`.

The postcondition carries the reviewed entry precondition assembled: `x0` the old data pointer,
`x1 = max (2 * capacity) 8`, `lr` `finish_grow`'s resume address and the allocator's 1024-byte frame
taken from the reviewed scratch region. The buffer's ownership triple travels as the contract's own
`CondOwn (OptOwn (MallocngInitBlock …))` argument, and `heapU8GrowStable` records that the decoder's
callee-saved registers and process state survive the call. -/
theorem heapVecU8_grow_step_to_realloc [RlpHeapPlaced] {h : HeapContext} (mpl : MultiPlacement)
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
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 52) s0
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
          memRegion (s0.sp - 8064#64) 6944)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 340#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_item_grow value rest p data capacity s0 hb hpc hrun hsp hx8 hx21)
    (F := memRegion (s0.sp - 8064#64) 8064 ∗
      (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
        memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  obtain ⟨hx8m, hx21m, hx24m, hstablem⟩ := hm
  apply SepWP.done hpcm hrunm
  intro hclm
  -- the item decode leaves the loop's stack pointer, so alignment and addresses carry over
  have hspm : sm.sp = s0.sp := hstablem.1
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *; rw [hspm]; exact hsp
  -- the item decode preserves `x21` and `x24` in the sense the growth stability needs
  have hst0 : heapU8GrowStable s0 sm :=
    heapU8GrowStable_of_itemStable hstablem (hx21m.trans (by rw [hx21])) (hx24m.trans (by rw [hx24]))
  -- the growth call, at the loop's own `sp` and the advanced cursor
  refine SepWP.mono
    (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost
        (heapVecU8_growCall_to_realloc sm (p + BitVec.ofNat 64 (heapU8Wire value).length)
          data p capacity capacity rest.length (heapU8Wire value ++ rest) hcap hpos hpcm hrunm
          hspal hclm)
        (F := (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
            memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
          MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
          memRegion (s0.sp - 8064#64) 6944)))
    ?_ (by wp_close_oom_default)
  · -- the loop's scratch region supplies the allocator frame and the two growth frames
    simp only [hspm]
    rw [heapU8_loop_scratch_frames s0.sp]
    unfold heapU8LoopLocals heapU8GrowResidue
    sep_entail
  · intro sf Pf hpc2 hrun2 hpost2
    obtain ⟨⟨hspf, h0, h1, h19, h20, hlr, hstable⟩, hQ⟩ := hpost2
    have hsp96 : sf.sp = s0.sp - 96#64 := by rw [hspf, hspm]
    refine ⟨⟨hsp96, h0, h1, h19, ?_, hlr, heapU8GrowStable_trans hst0 hstable⟩, ?_⟩
    · rw [h20, hsp96]; bv_arith
    rw [hspm] at hQ
    -- the growth call saved `grow_one`'s four words out of the state the item decode left; item
    -- stability makes them the words it would have saved from the loop state, which is the form
    -- this statement's postcondition names
    unfold heapU8ItemStable at hstablem
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := hstablem
    refine Entails.trans hQ ?_
    unfold heapU8GrowResidue heapU8GrowSaved Arm64.CType.CondOwn Arm64.CType.OptOwn
    simp only [Arm64.State.readReg64_writeReg64, Arm64.State.readReg64_setPC,
      Reg.x0, Reg.fp, Reg.lr, Reg.x19, Reg.x20, i13, i6, i5]
    sep_entail

/-- **The loop invariant's buffer, after a growth.**

The growth step hands the loop a `RawVec` whose capacity is `max (2 * capacity) 8` and whose data
pointer is the allocator's returned address, with an initialized prefix and an untouched spare
region. This is the same `Block ∗ prefix ∗ spare` triple the loop invariant carried before the
growth, so the invariant is re-established by the allocator's own postcondition. It is stated at the
reserve object's own `s0.sp`, which is where `finish_grow` puts `grow_one`'s result and where
`grow_one` reloads the new pair from. -/
theorem heapU8_loop_buffer_after_growth (J : MallocngIface) (γ : GhostName) (data : BitVec 64)
    (newSize : Nat) (kept : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp data (some (newSize, kept)) =
      J.Block γ data newSize ∗ (data ↦ₛ kept) ∗
        memRegion (data + BitVec.ofNat 64 kept.length) (newSize - kept.length) :=
  heapU8_optOwn_block J γ data newSize kept

/-- **A grown `RawVec`'s requested size is inside the reviewed ceiling.**

The loop's growth request is `max (2 * capacity) 8`; `heapU8Grow_ok` derives that it is within
`MallocngMaxAllocSize` from the caller's own `HeapResourcesFit`, so the contract's `ok` branch is a
fact rather than a case split. Stated here at the exact value the resume half reads. -/
theorem heapU8_grow_ok_value (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (capacity : Nat)
    (hcap : capacity ≤ 2 * capacity + 8) (hitem : capacity < n) :
    decide ((max (2 * capacity) 8 : Nat) ≤ MallocngMaxAllocSize) = true := by
  have h := heapU8Grow_ok h n s hf capacity capacity (Nat.le_refl _) hcap hitem
  rwa [heapU8Grow_request_value] at h

end CaseStudies.AlloyRlp.Proofs
