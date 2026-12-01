module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## What the reviewed allocator postcondition gives the decoder

`HeapVecU8AllocatorCall` supplies the three entry contracts from the single premise `hAlloc`. The
decoder side needs specific consequences of them, and every one is already a clause of the
unchanged reviewed specification rather than an assumption:

* **the request is inside the allocator's ceiling**, so the contract's `ok` branch applies. This
  comes from `HeapResourcesFit`'s own first conjunct (`heapMaxRequest n ≤ MallocngMaxAllocSize`)
  together with the growth-request bound `heapU8PushCapacity_request`;
* **the returned pointer is non-null**, because `OptOwn`'s `pureWf` on `some` says so — this is what
  rules out `grow_one`'s `handle_alloc_error` tail;
* **a live block token at the new size, its preserved prefix and the untouched spare region**, in
  exactly the nesting `heapOutput`'s success branch and `heapSuccessFrame` use;
* **the post-call budget and recovered environment**, so repeated growths compose.

No lemma here is a new premise: each unpacks a clause of `allocatorReallocSpec` /
`allocatorMallocSpec` at `ok = true`, and `ok = true` is discharged from the caller's own resource
domain. -/

/-! ### The `ok` branch -/

/-- **Every growth request is inside the allocator's ceiling.**

`HeapResourcesFit` bounds `heapMaxRequest n` by `MallocngMaxAllocSize`, and
`heapU8PushCapacity_request` bounds the growth routine's own new capacity by `heapMaxRequest n`. So
the reviewed contract's `ok` holds at every growth the decoder performs, turning its success clause
from a case split into a fact. -/
theorem heapU8Grow_ok (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (length capacity : Nat)
    (hlen : length ≤ capacity) (hcap : capacity ≤ 2 * length + 8) (hitem : length < n) :
    decide ((heapU8PushCapacity length capacity : Nat) ≤ MallocngMaxAllocSize) = true := by
  have hb := (heapU8PushCapacity_request h n s hf length capacity hlen hcap hitem).1
  exact decide_eq_true (Nat.le_trans hb hf.1)

/-- The request `grow_one` issues for a full buffer is `max (2 * capacity) 8`, which is
`heapU8PushCapacity capacity capacity`. -/
theorem heapU8Grow_request_value (capacity : Nat) :
    heapU8PushCapacity capacity capacity = max (2 * capacity) 8 := by
  unfold heapU8PushCapacity
  simp only [↓reduceIte]

/-- `allocatorReallocSpec`'s size argument well-formedness is vacuous: `SizeT` is `scalarTy 64`,
whose `pureWf` is `True`. So the reviewed contract asks for no side condition on the request
register beyond the ceiling it already checks. -/
theorem heap_allocatorSizeT_valWf (newSize : BitVec 64) :
    (Arm64.CType.SizeT.valWf newSize) = True := rfl

/-! ### The `realloc` postcondition, unfolded at `ok = true`

The specification's `post` is a `match` over the argument tuple with two local `let`s (`ok`,
`keptBs`, `b'`) and an `if` on `ok`. Below, the postcondition is rewritten to the `ok = true`
branch so callers can work with its pure part and its four spatial parts directly. The left side is
literally `allocatorReallocSpec ... |>.post`, so nothing is strengthened or weakened. -/

/-- **`realloc`'s postcondition at `ok = true`.**

Pure part: the old ownership is consumed (`CondOwn ... none`'s `pureWf` is `True`), the new
ownership's `pureWf` holds at `(newSize.toNat, keptBs)`, and the accounting bound is the contract's
own `MallocngStepBound (newSize.toNat + MaxAlignedAllocAlign)`.

Spatial part: the consumed old ownership (`emp`), the new `OptOwn` interpretation at the returned
pointer, the post-call environment at `b'`, and the callee's stack frame. -/
theorem heap_allocatorRealloc_post_ok {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (p newSize sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (newSize.toNat ≤ MallocngMaxAllocSize) = true) (s0 sf : State) :
    (allocatorReallocSpec J svc γ A 0#64).post (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0)
        s0 sf =
      (⌜(Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock J γ))).pureWf p none ∧
          (Arm64.CType.OptOwn (MallocngInitBlock J γ)).pureWf (sf.readReg64 .x0)
            (some (newSize.toNat,
              ((oldBlk.map Prod.snd).getD []).take newSize.toNat)) ∧
          MallocngCallAccounting 16
            (MallocngStepBound (newSize.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf⌝ ∗
        (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock J γ))).interp p none ∗
        (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp (sf.readReg64 .x0)
            (some (newSize.toNat, ((oldBlk.map Prod.snd).getD []).take newSize.toNat)) ∗
        MallocngPostEnv J γ A tp brkStart
            (mallocngReallocBudget true oldBlk newSize.toNat b) ivs0 s0 sf ∗
        stackFrameAt sp mallocngStackBytes) := by
  simp only [allocatorReallocSpec, hok, ite_true]

/-- The `malloc` postcondition at `ok = true`, in the same shape. `malloc` has no old ownership to
consume, so the pure part is just the new block's `pureWf` and the accounting bound, and the spatial
part has three components. -/
theorem heap_allocatorMalloc_post_ok {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (req : BitVec 64) (sp : BitVec 64) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (req.toNat ≤ MallocngMaxAllocSize) = true) (s0 sf : State) :
    (allocatorMallocSpec J svc γ A 0#64).post (req, sp, tp, brkStart, b, ivs0) s0 sf =
      (⌜(Arm64.CType.OptOwn (MallocngBlock J γ)).pureWf (sf.readReg64 .x0)
            (some (req.toNat, 16)) ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
        (Arm64.CType.OptOwn (MallocngBlock J γ)).interp (sf.readReg64 .x0)
            (some (req.toNat, 16)) ∗
        MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs0 s0 sf ∗
        stackFrameAt sp mallocngStackBytes) := by
  simp only [allocatorMallocSpec, hok, ite_true]

/-! ### The non-null returned pointer

`OptOwn T`'s interpretation at `some m` is `T.interp p m` and its `pureWf` at `some m` is
`p ≠ 0 ∧ T.pureWf p m`. So the `pureWf` conjunct of the postcondition above already says the
returned pointer is non-null, at the requested size and aligned. These two lemmas extract exactly
that, which is what `grow_one`'s `cbnz x0` success branch requires. -/

/-- **The `realloc` success branch returns a real pointer**, aligned, in range, and carrying at
least the requested number of bytes plus its preserved prefix. The old ownership is consumed. -/
theorem heap_allocatorRealloc_ok_shape {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (p newSize sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (newSize.toNat ≤ MallocngMaxAllocSize) = true) {s0 sf : State}
    (h : sf.mem ⊨ (allocatorReallocSpec J svc γ A 0#64).post
      (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0) s0 sf) :
    sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
      (sf.readReg64 .x0).toNat + newSize.toNat < 2^64 ∧
      (((oldBlk.map Prod.snd).getD []).take newSize.toNat).length ≤ newSize.toNat := by
  rw [heap_allocatorRealloc_post_ok p newSize sp oldBlk tp brkStart b ivs0 hok s0 sf,
    satisfies_pure_sepConj] at h
  have hwf := h.1.2.1
  exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩


/-- **The `malloc` success branch returns a real pointer.** -/
theorem heap_allocatorMalloc_ok_shape {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (req sp : BitVec 64) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (req.toNat ≤ MallocngMaxAllocSize) = true) {s0 sf : State}
    (h : sf.mem ⊨ (allocatorMallocSpec J svc γ A 0#64).post
      (req, sp, tp, brkStart, b, ivs0) s0 sf) :
    sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
      (sf.readReg64 .x0).toNat + req.toNat < 2^64 := by
  rw [heap_allocatorMalloc_post_ok req sp tp brkStart b ivs0 hok s0 sf,
    satisfies_pure_sepConj] at h
  have hwf := h.1.1
  exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩

/-! ### The block token, in the nesting `heapOutput` uses

`heapOutput`'s success branch wants `J.Block γ data (width * capacity)`, the initialized payload
`data ↦ₛ payload` and the untouched `memRegion (data + payload.length) (width*capacity -
payload.length)`. That is literally `MallocngInitBlock J γ`'s interpretation at
`(width * capacity, payload)`. This lemma states the equality so a caller holding the contract's
`OptOwn` interpretation can hand it straight to `heapSuccessFrame`. -/

/-- **`MallocngInitBlock`'s interpretation is exactly `heapOutput`'s success triple.** -/
theorem heap_initBlock_interp (J : MallocngIface) (γ : GhostName) (p : BitVec 64)
    (capacity : Nat) (payload : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp p (some (capacity, payload)) =
      (J.Block γ p capacity ∗ (p ↦ₛ payload) ∗
        memRegion (p + BitVec.ofNat 64 payload.length) (capacity - payload.length)) := rfl

/-- `MallocngInitBlock`'s `pureWf` at `(capacity, payload)`, spelled out. This is the source of the
non-null pointer, alignment, no-wrap and prefix-length facts `heap_allocatorRealloc_ok_shape`
extracts. -/
theorem heap_initBlock_pureWf (J : MallocngIface) (γ : GhostName) (p : BitVec 64)
    (capacity : Nat) (payload : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).pureWf p (some (capacity, payload)) =
      (p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + capacity < 2^64 ∧ payload.length ≤ capacity) := by
  show (p ≠ 0#64 ∧ (p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + capacity < 2^64 ∧
    payload.length ≤ capacity)) = _
  rw [show (p ≠ 0#64 ∧ (p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + capacity < 2^64 ∧
      payload.length ≤ capacity)) = (p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + capacity < 2^64 ∧
        payload.length ≤ capacity) from by
    apply propext
    constructor
    · intro h; exact ⟨h.1, h.2.2⟩
    · intro h; exact ⟨h.1, ⟨h.1, h.2⟩⟩]

/-! ### What a normal return of the reviewed contract gives the caller

`SubroutineOutcome`'s normal branch is `Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧ post`.
`Returned` already fixes `sf.pc = s0.lr` and `sf.sp = s0.sp`, so a normal return of the reviewed
`realloc` gives the caller what the growth step's resume half needs:

* `sf.sp = s0.sp` — the allocator popped its frame, so `finish_grow`'s saved cells are back where
  `heapU8FinishSavedConcrete` expects them;
* `CalleeSavedPreserved s0 sf` — `x19` (the new capacity) and `x20` (the result object) survive, which
  is what `heapVecU8_grow_return` and `heapVecU8_finish_realloc_ok` read;
* `MallocngProcPreserved s0 sf` — from the post's `MallocngCallAccounting`;
* the non-null pointer and the new block ownership, from `heap_allocatorRealloc_ok_shape`.

One thing the reviewed contract does **not** give, and should not: `sf.readReg64 .lr = s0.lr`. `lr`
is caller-saved in AAPCS64, and `finish_grow`'s own epilogue restores it from its saved frame
(`heapVecU8_finish_realloc_ok`'s post already states `sf.readReg64 .lr = entry.readReg64 .lr`). So the
`lr` conjunct of the earlier `heapU8ReallocCallee` checkpoint belongs to the caller-side epilogue, not
to the allocator's contract.

That is why nothing is missing: the allocator call contributes exactly the facts below, and the
decoder's own proved `finish_grow` epilogues contribute the rest. -/


/-- **A normal return of the reviewed `realloc` preserves the process and caller state.**

`Returned` fixes the stack pointer and `CallingConventionPreserved` the callee-saved registers; the
postcondition's `MallocngCallAccounting` supplies `MallocngProcPreserved`. -/
theorem heapU8Allocator_realloc_return_state {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (p newSize sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (newSize.toNat ≤ MallocngMaxAllocSize) = true) {s0 sf : State}
    (hcc : CallingConventionPreserved s0 sf)
    (h : sf.mem ⊨ (allocatorReallocSpec J svc γ A 0#64).post
      (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0) s0 sf) :
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf := by
  rw [heap_allocatorRealloc_post_ok p newSize sp oldBlk tp brkStart b ivs0 hok s0 sf,
    satisfies_pure_sepConj] at h
  exact ⟨hcc.1, hcc.2, h.1.2.2.1⟩

/-- **A normal return of the reviewed `realloc` hands back the new block**, in exactly the nesting
`heapOutput`'s success branch and `heapSuccessFrame` use: the live block token at the requested size,
the preserved prefix and the untouched spare region. -/
theorem heapU8Allocator_realloc_return_block {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (p newSize sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (newSize.toNat ≤ MallocngMaxAllocSize) = true) {s0 sf : State}
    (h : sf.mem ⊨ (allocatorReallocSpec J svc γ A 0#64).post
      (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0) s0 sf) :
    sf.mem ⊨ (J.Block γ (sf.readReg64 .x0) newSize.toNat ∗
      (sf.readReg64 .x0 ↦ₛ ((oldBlk.map Prod.snd).getD []).take newSize.toNat) ∗
      memRegion (sf.readReg64 .x0 + BitVec.ofNat 64
          (((oldBlk.map Prod.snd).getD []).take newSize.toNat).length)
        (newSize.toNat - (((oldBlk.map Prod.snd).getD []).take newSize.toNat).length)) := by
  rw [heap_allocatorRealloc_post_ok p newSize sp oldBlk tp brkStart b ivs0 hok s0 sf,
    satisfies_pure_sepConj] at h
  -- `h.2` is `CondOwn … none ∗ (new ownership ∗ (env ∗ frame))`, and the old side is `emp`
  have hrest := Satisfies.of_sep_right h.2
  have hnew := Satisfies.of_sep_left hrest
  exact hnew

/-- **A normal return of the reviewed `realloc` returns a non-null pointer.** -/
theorem heapU8Allocator_realloc_return_nonnull {J : MallocngIface} {svc : State → State}
    {γ : GhostName} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    (p newSize sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hok : decide (newSize.toNat ≤ MallocngMaxAllocSize) = true) {s0 sf : State}
    (h : sf.mem ⊨ (allocatorReallocSpec J svc γ A 0#64).post
      (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0) s0 sf) :
    sf.readReg64 .x0 ≠ 0#64 :=
  (heap_allocatorRealloc_ok_shape p newSize sp oldBlk tp brkStart b ivs0 hok h).1

end CaseStudies.AlloyRlp.Proofs
