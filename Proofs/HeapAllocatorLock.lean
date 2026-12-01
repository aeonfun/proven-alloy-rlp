module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMremap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 62 alloyRlpHeapMultiLib RlpHeapPlaced 23 rebase rho sub [0 → 88]

def heapAllocatorUnlockCharSyms := sym_chars_of% heapProg62
theorem heapAllocatorUnlockSyms_eq :
    heapLib62.text.symbols = toStringSymbols heapAllocatorUnlockCharSyms := rfl
theorem heapAllocatorUnlockSyms_fresh :
    allFreshCharSymbols heapAllocatorUnlockCharSyms = true := by decide
gen_placed_fnOffs heapPC62 heapLib62 heapAllocatorUnlockCharSyms
  heapAllocatorUnlockSyms_eq heapAllocatorUnlockSyms_fresh

/-- The extracted `__unlock(p)` is the real musl single-threaded release leaf. Its
fast path is `ldr w0, [p]; tbnz w0, #31, slow; ret`: when the lock word at `p`
is non-negative (in particular a plain recursive-lock count of zero) it reads
one 32-bit word and returns without writing memory or calling any helper.

The slow path (`lockVal` negative, i.e. waiters are queued) is deliberately
outside this leaf's domain and is covered by a later contract. This is a
genuine obligation on the actual `__libc_malloc_impl`/`__libc_free` paths;
it is not assumed or hooked. -/
def heapAllocatorUnlockSpec (p : BitVec 64) (w : BitVec 32) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = p ∧ w.toNat < 2^31⌝ ∗ (p ↦₃₂ w)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.readReg64 .x0 = w.zeroExtend 64⌝ ∗
    (p ↦₃₂ w)

/-- The real fast path of the extracted `__unlock(p)`: an uncontended
(non-negative) lock word is only read. The post state keeps the exact same
memory and physical resources, and returns the loaded word in `x0`. -/
theorem heapAllocator_unlock_ok [RlpHeapPlaced] (p : BitVec 64) (w : BitVec 32)
    (hw : w.toNat < 2^31) :
    subroutine_ok (heapPC62.rebase heapPl62.base (fun _ => none)) heapPl62.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorUnlockSpec p w)) := by
  suffices ht : subroutine_ok (heapPC62.rebase heapPl62.base (fun _ => none))
      ((heapPC62.rebase heapPl62.base (fun _ => none)).fnAddr "__unlock")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorUnlockSpec p w)) by
    simpa only [Program.fnAddr_rebase, heapPC62_fnOff_0x0, BitVec.add_zero] using ht
  simp only [heapAllocatorUnlockSpec]
  wp_entry
  subst p
  have hbit : (w.getLsbD 31) = false := by
    have : w.toNat < 2^31 := hw
    bv_bits
  wp_steps
  wp_done

/-! ## `__lock`, single-threaded fast path -/

gen_block_fetches heap 61 alloyRlpHeapMultiLib RlpHeapPlaced 70 rebase rho sub [0 → 276]
gen_placed_odd_sites heapPC61 heapLib61 heapTree61 heap61_code_eq heap61_tree_size
  via_placement heapPl61 heapPlaceable61 [0 → 8]

def heapAllocatorLockCharSyms := sym_chars_of% heapProg61
theorem heapAllocatorLockSyms_eq :
    heapLib61.text.symbols = toStringSymbols heapAllocatorLockCharSyms := rfl
theorem heapAllocatorLockSyms_fresh :
    allFreshCharSymbols heapAllocatorLockCharSyms = true := by decide
gen_placed_fnOffs heapPC61 heapLib61 heapAllocatorLockCharSyms
  heapAllocatorLockSyms_eq heapAllocatorLockSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapAllocator_lock_libc [RlpHeapPlaced] :
    heapPl61.ρ "__libc" = heapMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl61, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- A standalone `ADD Xd, Xn, #:lo12:T` word at an `R_AARCH64_ADD_ABS_LO12_NC` site that is *not*
the second half of a relaxable `ADRP`+`ADD` pair. `gen_placed_fetches` emits neither a
`pairStep` nor a fetch lemma there (the pair check requires both halves to write the same
register), yet the patched word is still fully determined: the unrelocated template with the
`:lo12:` immediate of the relocation target. -/
theorem fetch_addLo12_standalone {blk : CodeBlock} {pl : Placement} {prog : Program} {off : Nat}
    {r : RelocEntry} {w : BitVec 32}
    (hcode : prog.code = blk.patched pl) (hbase : prog.base = pl.base)
    (hr : blk.relocAt? off = some r) (hk : r.kind = .addLo12)
    (hnrel : blk.relaxableAt off = false)
    (hnrelPrev : off < 4 ∨ blk.relaxableAt (off - 4) = false)
    (hwd : blk.wordAt off = w) (hlt : off < 2 ^ 64)
    (hw : w &&& 0xffc00000#32 = 0x91000000#32)
    (hh : prog.hookAtOff? off = none) (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    prog.fetch (pl.base + BitVec.ofNat 64 off) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) ((lo12Of (blk.target pl r)).truncate 12) false) := by
  have hm4 : off < 4 ∨ blk.relaxedAt pl (off - 4) = false := by
    rcases hnrelPrev with h | h
    · exact .inl h
    · exact .inr (CodeBlock.relaxedAt_of_relaxableAt_false h)
  have hb2b : blk.b2bNext? r = none := by simp [CodeBlock.b2bNext?, hk]
  have hpatched : blk.patchedWord pl off = patchRelocWord r.kind (blk.wordAt off)
      (pl.base + BitVec.ofNat 64 off) (blk.relocTarget pl off r) :=
    CodeBlock.patchedWord_of_notRelaxed hr (CodeBlock.relaxedAt_of_relaxableAt_false hnrel) hm4
      (by rw [hk]; decide) (by simp [CodeBlock.undefWeakBranch, hk])
  rw [← hbase]
  rw [Program.fetch_of_readWordOff hlt hh
    (by rw [CodeBlock.readWordOff_patched hcode hal hlen, hpatched, hk,
      CodeBlock.relocTarget_of_b2bNext_none hb2b, hwd])]
  simp only [patchRelocWord]
  exact decode_addLo12Word hw (blk.target pl r)

/-- The `ADD X2, X3, #:lo12:__libc` head of the extracted `__lock`: the block's `ADRP` at offset
`0` writes `X3` while this `ADD` writes `X2`, so the two are not a relaxable pair and no
generated lemma covers the site. Its fetch is still determined by the block's relocation. -/
theorem heapAllocatorLock_addLo12_fetch [RlpHeapPlaced]
    (X : String → Option (State → State)) :
    (heapPC61.rebase heapPl61.base X).fetch (heapPl61.base + 4#64) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 3#5)
        ((lo12Of (heapPl61.ρ "__libc")).truncate 12) false) := by
  have hnh := hookAtOff?_rebase_of_placeable (lib := heapLib61) (pl := heapPl61)
    (b := heapPl61.base) (X := X) heap61_code_eq heap61_tree_size heapPlaceable61
    (by decide : (4 : Nat) < 4 * 70)
  have h := fetch_addLo12_standalone (blk := heapLib61.text) (pl := heapPl61)
    (prog := heapPC61.rebase heapPl61.base X) (off := 4)
    (r := { off := 4, kind := .addLo12, sym := "__libc" }) (w := 0x91000062#32)
    (by rfl) rfl (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) hnh (by decide) (by decide)
  have htgt : heapLib61.text.target heapPl61
      { off := 4, kind := .addLo12, sym := "__libc" } = heapPl61.ρ "__libc" := by
    have hl : lookup "__libc" heapLib61.text.symbols = none := by decide
    simp [CodeBlock.target, CodeBlock.resolve, addSignedAddr, hl]
  simpa [Reg.fromSPBits, Reg.gpr, htgt] using h

/-- The extracted `__lock(p)` is musl's recursive-lock acquire. Its head loads
`__libc.need_locks` and returns immediately through `cbz w2, 0x98` when that byte is zero. Under
the reviewed heap environment `need_locks` is `0`, so this leaf covers the whole acquire: the
lock word at `p` is never touched, no memory is written, and no syscall is issued.

The contended path (take atomic, then `futex` via `SVC #98`, which the engine deliberately
leaves unmodelled) is deliberately outside this leaf's domain and remains a real obligation, not
an assumption. -/
def heapAllocatorLockSpec (mpl : MultiPlacement) (p : BitVec 64) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = p⌝ ∗ ((mpl.ρ "__libc" + 3#64) ↦₈ 0#8)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.readReg64 .x0 = p ∧
      sf.readReg64 .x4 = p ∧
      sf.readReg64 .x3 = pageOf (mpl.ρ "__libc") ∧
      sf.readReg64 .x2 = 0#64 ∧
      sf.readReg64 .x1 = 0x80000001#64⌝ ∗
    ((mpl.ρ "__libc" + 3#64) ↦₈ 0#8)

/-- The real single-threaded `__lock` fast path, against the extracted block and the reviewed
`need_locks = 0` heap environment. Two steps cover the `ADRP`/`ADD` head, then `ldrb`/`sxtb`
reach the `cbz` and the function returns without touching the user lock word. -/
theorem heapAllocator_lock_ok [RlpHeapPlaced] (p : BitVec 64) :
    subroutine_ok (heapPC61.rebase heapPl61.base (fun _ => none)) heapPl61.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapAllocatorLockSpec heapMpl p)) := by
  suffices ht : subroutine_ok (heapPC61.rebase heapPl61.base (fun _ => none))
      ((heapPC61.rebase heapPl61.base (fun _ => none)).fnAddr "__lock")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapAllocatorLockSpec heapMpl p)) by
    simpa only [Program.fnAddr_rebase, heapPC61_fnOff_0x0, BitVec.add_zero] using ht
  simp only [heapAllocatorLockSpec]
  wp_entry
  subst p
  have hpc0 : s0.pc = heapPl61.base + 0#64 := by rw [hpc]; simp
  wp_step
  have h4 := heapAllocatorLock_addLo12_fetch (X := fun _ => none)
  wp_step
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
