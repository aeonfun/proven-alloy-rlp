module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-! ## The successful, allocating postcondition

`HeapModel` assembles the two *non-allocating* ends of the contract: `heapErrorPost` for the
ten error codes and `heapEmptyPost` for a successful decode with no allocation. The third case,
a successful decode that returns an allocated non-empty buffer, was still only a shape in
`heapOutput`.

This module closes that case. It is pure entailment over the reviewed contract: the caller
supplies exactly what a proved allocator entry contract hands back (a live block, its initialized
prefix, the untouched tail, a post-call budget and the recovered environment), and the result is
`heapCallSpec`'s own postcondition. No allocator behaviour, hook or extra precondition is assumed,
and the reviewed contract is not weakened: every allocator-chosen quantity is the existentially
bound `data`/`capacity`/`budget` of the post.

The one structural fact worth naming is that `heapOutput`'s success branch requires the record's
`data`/`capacity`, the block at `width * capacity`, the payload and the spare region to appear as
a single group, so the frame below nests them the way the postcondition does. -/

/-- `heap_postEnv_of_unchanged` at an arbitrary post-call budget instead of the context's own.
An allocating call changes the budget, so the success postcondition recovers the environment at
whatever budget the entry contract produced. -/
theorem heap_postEnv_env (h : HeapContext) (mpl : Obj.MultiPlacement) (budget : MallocngBudget)
    {s0 sf : State} (htp : sf.tpidrEl0 = s0.tpidrEl0)
    (hbrk : sf.brk = s0.brk) (hstart : sf.brkStart = s0.brkStart)
    (hperm : sf.mem.perm = s0.mem.perm) :
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
        budget h.dynamicIvs s0 ⊢
      MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
        budget h.dynamicIvs s0 sf := by
  unfold MallocngPostEnv
  apply Entails.sepExists_right h.dynamicIvs
  apply Entails.pure_right (heap_noOrphan_of_perm h.dynamicIvs hperm)
  simp only [MallocngEnv, htp, hbrk, hstart]
  exact Entails.refl _

/-- Everything a successful `decode_vec_u8` call owns after the allocator has returned, laid out
in the nesting `heapOutput`'s success branch produces: the record written to the caller's output,
then the live block, the initialized payload and the allocator-owned spare capacity as one group.

`budget` is the post-call budget and the environment is the *post-call* environment: an allocating
call moves the program break and changes the budget, so a caller that holds the stock entry
contract's postcondition holds `MallocngPostEnv` at `budget`, not the pre-call `MallocngEnv`. -/
def heapSuccessFrame (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes payload : List UInt8) (data : BitVec 64) (width capacity length consumed : Nat)
    (budget : MallocngBudget) (s0 sf : State) : SepProp :=
  inputBytes m.input bytes ∗
    (pointsToBytes m.output ((heapRecord data.toNat capacity
        ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) ∗
      (h.iface.Block h.γ data (width * capacity) ∗
        (pointsToBytes data (payload.map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 payload.length)
            (width * capacity - payload.length)))) ∗
    memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
    heapLibraryData mpl ∗
    MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget h.dynamicIvs s0 sf

/-- The same frame in the flat nesting a caller naturally holds after `bind_sepPost` and
`sep_frame`: the record first, then block, payload and spare region as siblings. -/
theorem heapSuccessFrame_flat (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes payload : List UInt8) (data : BitVec 64) (width capacity length consumed : Nat)
    (budget : MallocngBudget) (s0 sf : State) :
    heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf =
      inputBytes m.input bytes ∗
        pointsToBytes m.output ((heapRecord data.toNat capacity
          ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) ∗
        h.iface.Block h.γ data (width * capacity) ∗
        pointsToBytes data (payload.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 payload.length)
          (width * capacity - payload.length) ∗
        memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
        heapLibraryData mpl ∗
        MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget
          h.dynamicIvs s0 sf := by
  unfold heapSuccessFrame
  ac_rfl

/-- A successful call that allocated but whose allocation was already released (the decoder's
error-cleanup order) recovers the unchanged environment instead. This is the frame that pairs with
`heapErrorPost`, and it is stated here so both successful shapes are available in one place. -/
theorem heapSuccessFrame_env_of_unchanged (h : HeapContext) (mpl : Obj.MultiPlacement)
    (m : CallMemory) (bytes payload : List UInt8) (data : BitVec 64)
    (width capacity length consumed : Nat) (budget : MallocngBudget) (s0 sf : State)
    (htp : sf.tpidrEl0 = s0.tpidrEl0) (hbrk : sf.brk = s0.brk)
    (hstart : sf.brkStart = s0.brkStart) (hperm : sf.mem.perm = s0.mem.perm) :
    inputBytes m.input bytes ∗
        pointsToBytes m.output ((heapRecord data.toNat capacity
          ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) ∗
        h.iface.Block h.γ data (width * capacity) ∗
        pointsToBytes data (payload.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 payload.length)
          (width * capacity - payload.length) ∗
        memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
        heapLibraryData mpl ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget h.dynamicIvs s0 ⊢
      heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf := by
  rw [heapSuccessFrame_flat]
  have hen := heap_postEnv_env h mpl budget htp hbrk hstart hperm
  repeat' (apply sepConj_mono_right)
  exact hen

/-- The pure side conditions `heapOutput`'s success branch states, named so the two formulations
below agree syntactically. -/
def heapSuccessPure (data : BitVec 64) (width capacity : Nat) (result : HeapResult) : Prop :=
  result.payload.length = width * result.length ∧ result.length ≤ capacity ∧
    data ≠ 0#64 ∧ data.toNat % width = 0 ∧
    data.toNat + width * capacity ≤ 2^64 ∧
    (result.length = 0 ↔ capacity = 0) ∧
    (capacity = 0 → data = BitVec.ofNat 64 width)

@[simp] theorem heapSuccessPure_eta (data : BitVec 64) (width capacity length consumed : Nat)
    (payload : List UInt8) :
    heapSuccessPure data width capacity ⟨payload, length, consumed, 0⟩ =
      (payload.length = width * length ∧ length ≤ capacity ∧ data ≠ 0#64 ∧
        data.toNat % width = 0 ∧ data.toNat + width * capacity ≤ 2^64 ∧
        (length = 0 ↔ capacity = 0) ∧ (capacity = 0 → data = BitVec.ofNat 64 width)) :=
  rfl

/-- `heapOutput` at a successful result with a non-zero capacity, in flat form with the pure part
spelled out. The zero-capacity branch is `heapEmptyFrame`'s, so this lemma assumes `capacity ≠ 0`;
the sentinel clause survives in the pure part because it comes from the same `if` the machine code
writes. -/
theorem heapOutput_success (h : HeapContext) (out data : BitVec 64) (width capacity length
    consumed : Nat) (payload : List UInt8) (hcap : capacity ≠ 0) :
    heapOutput h out data width capacity ⟨payload, length, consumed, 0⟩ =
      pointsToBytes out ((heapRecord data.toNat capacity
          ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) ∗
        ⌜payload.length = width * length ∧ length ≤ capacity ∧ data ≠ 0#64 ∧
          data.toNat % width = 0 ∧ data.toNat + width * capacity ≤ 2^64 ∧
          (length = 0 ↔ capacity = 0) ∧
          (capacity = 0 → data = BitVec.ofNat 64 width)⌝ ∗
        h.iface.Block h.γ data (width * capacity) ∗
        pointsToBytes data (payload.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 payload.length)
          (width * capacity - payload.length) := by
  have herr : ¬ ((⟨payload, length, consumed, (0 : Nat)⟩ : HeapResult).error ≠ 0) := by
    simp
  unfold heapOutput
  rw [ite_eq_right herr, ite_eq_right hcap]

/-- **The successful allocating postcondition.** A caller that has run the stock allocator entry
contract and holds the recovered environment at the post-call budget satisfies `heapCallSpec`'s
postcondition for a non-empty result.

Every quantity the allocator chooses (`data`, `capacity`, `budget`) is the postcondition's own
existential, and the arithmetic side conditions are the ones `heapOutput` already asks for; nothing
here re-derives an allocator fact or adds a premise the reviewed contract does not have. -/
theorem heap_success_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial payload : List UInt8) (data : BitVec 64) (width capacity length consumed : Nat)
    (budget : MallocngBudget)
    (hlen : payload.length = width * length) (hcount : length ≤ capacity)
    (hne : data ≠ 0#64) (halign : data.toNat % width = 0)
    (hnw : data.toNat + width * capacity ≤ 2^64) (hzero : length = 0 ↔ capacity = 0)
    (hcap : capacity ≠ 0) (hreq : width * capacity ≤ heapMaxRequest bytes.length)
    (hbudget : HeapBudgetPost h bytes.length (width * capacity) budget)
    {s0 sf : State} (hret : sf.readReg64 .x0 = 0#64)
    (hproc : MallocngProcPreserved s0 sf) :
    heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf ⊢
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
        ⟨payload, length, consumed, 0⟩).post m s0 sf := by
  have hproc' : MallocngProcPreserved s0 sf := hproc
  rw [heapSuccessFrame_flat]
  dsimp only [heapCallSpec]
  refine Entails.sepExists_right data (Entails.sepExists_right capacity
    (Entails.sepExists_right budget ?_))
  apply Entails.pure_right ⟨hret, hreq, hbudget, hproc'⟩
  rw [heapOutput_success h m.output data width capacity length consumed payload hcap]
  have hp : (⌜payload.length = width * length ∧ length ≤ capacity ∧ data ≠ 0#64 ∧
      data.toNat % width = 0 ∧ data.toNat + width * capacity ≤ 2^64 ∧
      (length = 0 ↔ capacity = 0) ∧
      (capacity = 0 → data = BitVec.ofNat 64 width)⌝ : SepProp) = ⌜True⌝ := by
    simp [hlen, hcount, hne, halign, hnw, hzero, hcap]
  rw [hp, pure_true_sepConj]
  sep_entail

/-- **The successful allocating postcondition, non-emptiness derived.**

The previous statement asks for `capacity ≠ 0`. That is not an extra premise: `heapOutput` itself
ties capacity to length (`length = 0 ↔ capacity = 0`), so any non-empty payload forces a non-zero
capacity. Stating the lemma this way means a caller only has to produce the allocator's own facts,
never a fact about which branch of `heapOutput` applies. -/
theorem heap_success_post_of_nonempty (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial payload : List UInt8) (data : BitVec 64)
    (width capacity length consumed : Nat) (budget : MallocngBudget)
    (hlen : payload.length = width * length) (hcount : length ≤ capacity)
    (hne : data ≠ 0#64) (halign : data.toNat % width = 0)
    (hnw : data.toNat + width * capacity ≤ 2^64) (hzero : length = 0 ↔ capacity = 0)
    (hlength : 0 < length)
    (hreq : width * capacity ≤ heapMaxRequest bytes.length)
    (hbudget : HeapBudgetPost h bytes.length (width * capacity) budget)
    {s0 sf : State} (hret : sf.readReg64 .x0 = 0#64)
    (hproc : MallocngProcPreserved s0 sf) :
    heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf ⊢
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
        ⟨payload, length, consumed, 0⟩).post m s0 sf := by
  have hcap : capacity ≠ 0 := fun hc => by
    have := hzero.mpr hc
    omega
  exact heap_success_post h mpl m bytes initial payload data width capacity length consumed budget
    hlen hcount hne halign hnw hzero hcap hreq hbudget hret hproc

/-- The pure-state form of the successful postcondition, mirroring `heapPureEmptyPost`, so the
allocating path's machine proof only has to produce the register value, the unchanged process
state and the frame entailment. -/
def heapPureSuccessPost (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes payload : List UInt8) (data : BitVec 64) (width capacity length consumed : Nat)
    (budget : MallocngBudget) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = 0#64 ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf)

/-- The successful allocating path lifted to the framed statement `heap_pure_empty_lift` uses.
This is the shape a machine-level proof of the growth step discharges: run the decoder to the
success return, then hand the resulting frame to `heap_success_post`. -/
theorem heap_pure_success_lift (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial payload : List UInt8) (data : BitVec 64) (width capacity length consumed : Nat)
    (budget : MallocngBudget)
    (hlen : payload.length = width * length) (hcount : length ≤ capacity)
    (hne : data ≠ 0#64) (halign : data.toNat % width = 0)
    (hnw : data.toNat + width * capacity ≤ 2^64) (hzero : length = 0 ↔ capacity = 0)
    (hcap : capacity ≠ 0) (hreq : width * capacity ≤ heapMaxRequest bytes.length)
    (hbudget : HeapBudgetPost h bytes.length (width * capacity) budget)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (heapPureSuccessPost h mpl m bytes payload data width capacity length consumed budget s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
          ⟨payload, length, consumed, 0⟩).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (heap_success_post h mpl m bytes initial payload data width capacity
      length consumed budget hlen hcount hne halign hnw hzero hcap hreq hbudget hret hproc))) hm

end CaseStudies.AlloyRlp.Proofs
