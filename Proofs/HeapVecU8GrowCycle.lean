module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowStem
public import VerifiedLibraries.Mallocng.Proofs.GhostToken
public import VerifiedLibraries.Mallocng.Proofs.Accounting
public import ProofLib.StdStartup.NonVmSteps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## Arithmetic and ownership facts of one growth

A growth replaces the loop's `RawVec` `(capacity, data)` by `(max (2 * capacity) 8, data')` where
`data'` is the allocator's returned pointer, and — by the reviewed `realloc` contract — the
initialized prefix is unchanged and the spare region is the new capacity minus that prefix.

These are the facts the loop induction needs once the allocator has returned. The interesting one is
`heapU8_growth_kept`: the reviewed contract truncates the old prefix to the new request, and at a
growth that truncation is the identity because the loop invariant already says the prefix fits in the
old capacity. The rest is the reviewed `OptOwn` interpretation of the new block
(`heapU8_optOwn_block`), which is the same triple the loop carries.

The module also carries what the step-to-call join needs beyond its spatial half:
`heapAllocIface_facts` substantiates the interface facts at the reviewed witness as a theorem rather
than a premise, and `heapU8_oom_of_start_frame` restates the contract's `MallocngOomCond` at the
caller's own start state, which is the form a call site after a register-and-stack prologue can
discharge.

**Open item, recorded rather than assumed.** The join itself
(`+380` → the allocator's return at `finish_grow + 44`) is not yet closed. Its spatial half is
`heapU8_growth_entry_frame` composed with `heapVecU8_realloc_call_block12`, which is available. What
is missing is the `oom` slot: the reviewed call reports `MallocngOomCond … sm sf` at the allocator's
entry state `sm`, while the composition must report it at the loop's state `s0`, and closing that gap
needs the two facts `heapU8_oom_of_start_frame` consumes — `sm`'s process state and its per-address
mapped/unmapped verdict agreeing with `s0`'s. The step's `sepPost` postcondition does not currently
expose either. They are properties of the decoder prologue (register writes and stack stores inside
the already-owned 8192-byte scratch region), so they are provable, but they have to be stated and
extracted from the step, not assumed at the join. -/

/-- The new capacity is at least the old one, so the request never shrinks the buffer. -/
theorem heapU8_growth_capacity_le (capacity : Nat) : capacity ≤ max (2 * capacity) 8 := by
  omega

/-- The new capacity is strictly positive, so `grow_one`'s successor state is never a null buffer. -/
theorem heapU8_growth_capacity_pos (capacity : Nat) : 0 < max (2 * capacity) 8 := by
  have := Nat.le_max_right (2 * capacity) 8
  omega

/-- The request fits in 64 bits, so the `BitVec` cast the code passes in `x1` has the request as its
`toNat`. -/
theorem heapU8_growth_request_toNat (capacity : Nat) (hcap : capacity < 2 ^ 62) :
    (BitVec.ofNat 64 (max (2 * capacity) 8)).toNat = max (2 * capacity) 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The reviewed `realloc`'s prefix truncation is the identity at a growth.**

The contract hands back `((oldBlk.map Prod.snd).getD []).take newSize.toNat`. At the loop's own
`oldBlk = some (capacity, pfx)` and `newSize.toNat = max (2 * capacity) 8`, the old prefix is a
sub-list of the result because `pfx.length ≤ capacity ≤ max (2 * capacity) 8`. So the grown buffer
holds exactly the bytes it held before, which is what lets the loop invariant be re-established by
rewriting rather than by a case split. -/
theorem heapU8_growth_kept (capacity : Nat) (pfx : List (BitVec 8)) (hcap : capacity < 2 ^ 62)
    (hpfx : pfx.length ≤ capacity) :
    (((some (capacity, pfx) : Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take
        (BitVec.ofNat 64 (max (2 * capacity) 8)).toNat = pfx := by
  rw [heapU8_growth_request_toNat capacity hcap]
  simp only [Option.map_some, Option.getD_some]
  exact List.take_of_length_le (Nat.le_trans hpfx (heapU8_growth_capacity_le capacity))

/-- **The grown buffer is again the loop invariant's triple.**

The reviewed contract's `OptOwn (MallocngInitBlock …)` interpretation at
`(max (2 * capacity) 8, pfx)` is the same `Block ∗ prefix ∗ spare` shape the loop invariant carries,
with the spare region at the new capacity. So after a growth the loop's ownership invariant is
re-established by the allocator's own postcondition; nothing is assumed about the layout. -/
theorem heapU8_growth_invariant (γ : GhostName) (data : BitVec 64) (capacity : Nat)
    (pfx : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ)).interp data
        (some (max (2 * capacity) 8, pfx)) =
      heapAllocIface.Block γ data (max (2 * capacity) 8) ∗ (data ↦ₛ pfx) ∗
        memRegion (data + BitVec.ofNat 64 pfx.length)
          (max (2 * capacity) 8 - pfx.length) :=
  heapU8_optOwn_block heapAllocIface γ data (max (2 * capacity) 8) pfx

/-- The same at the interface the reviewed `heapCallSpec` uses, which is the form a loop-level
statement at `h.iface := mallocngIface` consumes. -/
theorem heapU8_growth_invariant_concrete (γ : GhostName) (data : BitVec 64) (capacity : Nat)
    (pfx : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock mallocngIface γ)).interp data
        (some (max (2 * capacity) 8, pfx)) =
      mallocngIface.Block γ data (max (2 * capacity) 8) ∗ (data ↦ₛ pfx) ∗
        memRegion (data + BitVec.ofNat 64 pfx.length)
          (max (2 * capacity) 8 - pfx.length) :=
  heapU8_optOwn_block mallocngIface γ data (max (2 * capacity) 8) pfx

/-! ## The reviewed `realloc` entry precondition is a frame of the growth step

`heapVecU8_grow_step_block12`'s postcondition is the reviewed entry precondition — the consumed
ownership at the loop's own `(capacity, pfx)`, the allocator environment and its 1024-byte frame —
beside the decoder-side residue: the two `RawVec` cells, `finish_grow`'s result object and saved
frame, `grow_one`'s saved words, the loop's remaining locals, and the 6944 spare scratch bytes.

The call consumes exactly the first group, so the join only has to name the second group as its
frame. `heapU8_growth_entry_frame` records that the growth step's postcondition is that split, with
`heap_block_condOwn` unfolding the ownership to the three pieces the interface's `Block` token,
prefix and spare region. -/

/-- **The growth step's postcondition, split into the call's precondition and its frame.**

The right-hand side is `heapVecU8_realloc_call_block12`'s precondition (the first three
conjuncts) plus the frame the join carries past the call. Everything is the same proved assertion,
re-associated; the identity of the kept prefix is `heapU8_growth_kept`. -/
theorem heapU8_growth_entry_frame [RlpHeapPlaced] (γ : GhostName) (data : BitVec 64)
    (capacity : Nat)
    (pfx : List (BitVec 8)) (sp cursor p : BitVec 64) (remaining : Nat) (rest : List UInt8)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s0 : State) :
    (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
          data (some (some (capacity, pfx))) ∗
        MallocngEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart b ivs s0 ∗
        stackFrameAt (sp - 96#64) mallocngStackBytes ∗
        (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
        (sp + 8#64) ↦₆₄ data ∗
        memRegion (sp - 56#64) 24 ∗
        heapU8FinishSavedConcrete sp sp capacity ∗
        memRegion (sp - 64#64) 8 ∗
        heapU8GrowSaved (sp - 64#64)
          (((s0.writeReg64 .x0 sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC
            heapPl65.base) ∗
        heapU8GrowResidue sp cursor capacity remaining p rest ∗
        memRegion (sp - 8064#64) 6944 =
      ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
            data (some (some (capacity, pfx))) ∗
          MallocngEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart b ivs s0 ∗
          stackFrameAt (sp - 96#64) mallocngStackBytes) ∗
        ((sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
          (sp + 8#64) ↦₆₄ data ∗
          memRegion (sp - 56#64) 24 ∗
          heapU8FinishSavedConcrete sp sp capacity ∗
          memRegion (sp - 64#64) 8 ∗
          heapU8GrowSaved (sp - 64#64)
            (((s0.writeReg64 .x0 sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC
              heapPl65.base) ∗
          heapU8GrowResidue sp cursor capacity remaining p rest ∗
          memRegion (sp - 8064#64) 6944) := by
  ac_rfl

/-! ## The growth step and the stock `realloc` call, joined

With the split in hand the join is `SepWP.seq` on
`heapVecU8_grow_step_block12` (to the allocator's entry) and
`heapVecU8_realloc_call_block12` (to its return), re-establishing the loader's `CodeLoaded` at the
entry with `MultiPlacedLib.seq_codeLoaded` inside the first step's continuation. The call's `ok` is
the reviewed ceiling test, discharged from the loop's numeric bound
(`heapU8_growth_request_toNat`), and its `ldBlk` pure obligation is `heap_block_pureWf` applied to
the token the loop holds — the interface facts are the theorem `mallocngIfaceFacts_ok`. -/

/-- The reviewed ceiling test at the request the decoder actually passes in `x1`. -/
theorem heapU8_growth_ceiling (capacity : Nat) (hcap : capacity < 2 ^ 62)
    (hok : decide (max (2 * capacity) 8 ≤ MallocngMaxAllocSize) = true) :
    decide ((BitVec.ofNat 64 (max (2 * capacity) 8)).toNat ≤ MallocngMaxAllocSize) = true := by
  rw [heapU8_growth_request_toNat capacity hcap]
  exact hok

/-- **Alignment is inherited by the allocator entry.**

The loop's `sp` is 16-byte aligned and the allocator is entered 96 bytes below it, which is again a
multiple of 16. So the entry invariant the `subroutine_ok` transport asks for comes from the
decoder's own `hsp`, not from a new premise. -/
theorem heapU8_growth_entry_aligned (sp : BitVec 64) (hsp : (sp &&& 0b1111#64) == 0#64) :
    ((sp - 96#64) &&& 0b1111#64) == 0#64 := by
  bv_bits

/-- The `HeapContext` the growth cycle is proved at: the reviewed witness's interface, the loop's own
`γ`, thread pointer, initial break, budget and interval list.

`heapVecU8_grow_step_block12` is stated at an arbitrary `h : HeapContext`; at this one its
`h.iface` is definitionally `heapAllocIface`, which is the interface `hAlloc` is stated at, so the
step and the call meet without a rewrite. The `staticIvs` field is irrelevant to the growth: no
clause the growth touches reads it. -/
def heapAllocCtx (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) : HeapContext :=
  ⟨heapAllocIface, γ, tp, brkStart, b, ivs, []⟩

@[simp] theorem heapAllocCtx_iface (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    (heapAllocCtx γ tp brkStart b ivs).iface = heapAllocIface := rfl

@[simp] theorem heapAllocCtx_γ (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    (heapAllocCtx γ tp brkStart b ivs).γ = γ := rfl

/-- **The interface facts at `heapAllocIface`, re-derived rather than assumed.**

`heapAllocIface` is definitionally `mallocngIface`, and each field of `MallocngIfaceFacts` is a
proved theorem about that witness in the upstream development. This bundles them at the alias the
AlloyRlp package uses, so no `MallocngIfaceFacts` hypothesis is ever a premise of a theorem here. -/
theorem heapAllocIface_facts : MallocngIfaceFacts heapAllocIface where
  init                 := mallocngPlacedInit_ok
  init_resources       := mallocngInitResources_ok
  heap_split_runtime   := mallocngHeap_split_runtime
  heap_roSplit         := mallocngHeap_roSplit
  block_noRO           := mallocngBlock_noRO
  block_nonnull        := mallocngBlock_nonnull
  block_exclusive      := mallocngBlock_exclusive
  heap_footprint_bound := mallocngHeap_footprint_bound

/-! ## The allocator's `oom` clause, restated at the caller's own start state

`MallocngOomCond svc req peak s0 sf` reads its start state `s0` in exactly two places: the process
state it says is preserved (`fs`, `trace`, `sigActions`), and the mapping predicate it compares `sf`
against. So an OOM outcome observed from a start state `sm` that agrees with the caller's `s0` on
those fields, and has the same mapped/unmapped verdict everywhere, is the same outcome stated at `s0`.

A call site needs exactly this: the reviewed allocator contract is entered not at the composition's
own start state but after the decoder's prologue of register writes and stack stores. Those steps
change neither the process state nor which bytes are mapped, so the contract's `oom` can be reported
at the caller's state without weakening it — which is what keeps the reviewed contract's OOM clause
propagated rather than assumed away. -/
theorem heapU8_oom_of_start_frame {svc : State → State} {req peak : Nat} {s0 sm sf : State}
    (hfs : sm.fs = s0.fs) (htr : sm.trace = s0.trace) (hsig : sm.sigActions = s0.sigActions)
    (hmap : ∀ a, (sm.mem.perm a).mapped = (s0.mem.perm a).mapped)
    (ho : MallocngOomCond svc req peak sm sf) : MallocngOomCond svc req peak s0 sf := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  refine ⟨h1.trans hfs, h2.trans htr, h3.trans hsig, ?_, h5⟩
  obtain ⟨ivs, hlen, hsum, hcov⟩ := h4
  refine ⟨ivs, hlen, hsum, fun a ha => ?_⟩
  rcases hcov a ha with hm | hi
  · exact Or.inl (by rw [← hmap a]; exact hm)
  · exact Or.inr hi

/-! ## Composing a state-indexed `sepPost` step with its continuation

The reviewed allocator contracts are stated with `sepPostState` (their spatial postcondition is a
function of the exit state, because the returned pointer is), while `ProofLib` frames and sequences
only constant-`Q` `sepPost` steps. These two lemmas close that gap in the state-indexed case, so a
call site can frame the allocator call and hand its state-dependent post to the continuation. -/

/-- Frame a state-indexed `sepPost` step with an invariant spatial resource `F`. -/
theorem sepPostState_frame {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {Inv : State → Prop} {Q Qf : State → SepProp} {oom : State → SepProp}
    (h : SepWP prog target_pc s P (sepPostState Inv Q) oom)
    (hQ : ∀ sf, Q sf ∗ F ⊢ Qf sf)
    (hoom : ∀ sf R', sf.status = .OutOfMemory →
      (sf.mem ⊨ oom sf ∗ (F ∗ R')) → (sf.mem ⊨ oom sf ∗ R')) :
    SepWP prog target_pc s (P ∗ F) (sepPostState Inv Qf) oom := by
  rw [SepWP] at h ⊢
  intro R hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_mono (h (F ∗ R) hm) ?_ (fun sf hoom_st hmo => hoom sf R hoom_st hmo)
  rintro sf _ _ ⟨P1, hmf, hInv, hQent⟩
  rw [← sepConj_assoc] at hmf
  exact ⟨P1 ∗ F, hmf, hInv, Entails.trans (sepConj_mono_left hQent) (hQ sf)⟩

/-- Sequence a state-indexed `sepPost` step to `mid_pc` with its continuation, framing `F`. -/
theorem sepPostState_bind {prog : Program} {mid_pc target_pc : BitVec 64} {s : State}
    {P P1 F : SepProp} {Q1 : State → SepProp} {Inv1 : State → Prop}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (h1 : SepWP prog mid_pc s P1 (sepPostState Inv1 Q1) oom)
    (hpre : P ⊢ P1 ∗ F)
    (h2 : ∀ s1 : State, s1.pc = mid_pc → s1.status = .Running → Inv1 s1 →
      SepWP prog target_pc s1 (Q1 s1 ∗ F) post oom)
    (hoom : ∀ sf R', sf.status = .OutOfMemory →
      (sf.mem ⊨ oom sf ∗ (F ∗ R')) → (sf.mem ⊨ oom sf ∗ R')) :
    SepWP prog target_pc s P post oom := by
  apply SepWP.weaken_pre hpre
  refine SepWP.seq
    (h1 := sepPostState_frame h1 (F := F) (Qf := fun sf => Q1 sf ∗ F)
      (fun _ => Entails.refl _) hoom) ?_
  intro s1 P_m hpc1 hrun1 ⟨hInv1, hent1⟩
  exact SepWP.weaken_pre hent1 (h2 s1 hpc1 hrun1 hInv1)

/-! ## What the growth step and the stock call still need between them

`heapVecU8_grow_step_block12` runs the loop head at `+380` to the allocator's real entry, leaving
exactly the reviewed `realloc` entry precondition; `heapVecU8_realloc_call_block12` runs the allocator
from there to its return at `finish_grow + 44` with the reviewed contract's postcondition; and
`sepPostState_bind` above composes such a pair. So the join is articulation, not a new principle.

The one input it takes beyond those pieces is the pair of facts below about the state between the
loop head and the allocator's entry. They are not allocator, machine or decoder facts, and they are not
input restrictions: the prologue between the two points consists of register writes and stores inside
the 8192-byte scratch region the loop already owns, so it neither advances the process state nor
changes which bytes are mapped. That is exactly what `heapU8_oom_of_start_frame` consumes in order to
report the reviewed contract's `oom` at the loop's own start state `s0`, which is the state a caller of
the composite knows — so the reviewed OOM clause is propagated across the join rather than assumed
away.

Two of the four fields are already supplied by proved machine facts rather than by a caller:
`heapU8_growth_prologue_frame_of_vm` builds the `mapped_eq` field from `VmFieldsPreserved`, which
`ProofLib.StdStartup.Steps.of_nonVm_running` derives for a run whose `svc` is the standard handler and
whose externs are unfetched. Only the three process-state fields remain to be read off the growth
step's own run, and `SepWP.seq_nonVm` is the cut that hands them out. -/

/-- **The growth prologue's frame facts.** The state between the loop head `+380` and the allocator's
entry differs from the loop's own start state only in registers and in bytes of the scratch region the
loop already owns, so it agrees with it on the process state and on which bytes are mapped. -/
structure heapU8_growth_prologue_frame (s0 sm : State) : Prop where
  /-- The process state the reviewed OOM clause says is preserved is untouched by the prologue. -/
  fs_eq : sm.fs = s0.fs
  trace_eq : sm.trace = s0.trace
  sigActions_eq : sm.sigActions = s0.sigActions
  /-- No byte changes its mapped/unmapped verdict across the prologue. -/
  mapped_eq : ∀ a, (sm.mem.perm a).mapped = (s0.mem.perm a).mapped

/-- The prologue facts are precisely what restates the reviewed `oom` at the caller's start state. -/
theorem heapU8_growth_prologue_frame.oom {svc : State → State} {req peak : Nat}
    {s0 sm sf : State} (h : heapU8_growth_prologue_frame s0 sm)
    (ho : MallocngOomCond svc req peak sm sf) : MallocngOomCond svc req peak s0 sf :=
  heapU8_oom_of_start_frame h.fs_eq h.trace_eq h.sigActions_eq h.mapped_eq ho

/-- **The mapped-verdict half comes from the machine, not from a caller.**

`VmFieldsPreserved` records that a run with no `mmap`-class syscall leaves every address's permission
untouched, and `ProofLib.StdStartup.Steps.of_nonVm_running` derives it for any run of a program whose
`svc` is the standard handler and whose externs are unfetched — which is the decoder's own situation
(`heapU8_decoder_callable`). So the prologue's `mapped_eq` is read off that field, and
`SepWP.seq_nonVm` is the way to obtain it at a cut point. -/
theorem heapU8_growth_prologue_frame_of_vm (s0 sm : State)
    (hvm : ProofLib.StdStartup.VmFieldsPreserved s0 sm)
    (hfs : sm.fs = s0.fs) (htr : sm.trace = s0.trace) (hsig : sm.sigActions = s0.sigActions) :
    heapU8_growth_prologue_frame s0 sm where
  fs_eq := hfs
  trace_eq := htr
  sigActions_eq := hsig
  mapped_eq a := by rw [hvm.perm_eq a]

end CaseStudies.AlloyRlp.Proofs
