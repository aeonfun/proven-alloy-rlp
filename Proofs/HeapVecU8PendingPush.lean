module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorError
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC12 then some (.const ``heapPurePC12 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC12_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC12_" "heapPurePC12_")) us)
      else none
    | _ => none
  let .thmInfo ci ← getConstInfo ``heapVecU8_grow_push | throwError "expected checked proof"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `heapVecU8_pure_grow_push
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

/-- Registers restored by the real decoder after a growth call. -/
structure HeapU8PushRegs (s0 sf : State) : Prop where
  suffix : sf.readReg64 .x20 = s0.readReg64 .x20
  arg1 : sf.readReg64 .x1 = s0.readReg64 .x23
  arg2 : sf.readReg64 .x2 = s0.readReg64 .x22

/-- The same wrapper arguments and suffix survive ordinary loop iterations. -/
structure HeapU8LoopRegs (s0 sf : State) : Prop where
  suffix : sf.readReg64 .x20 = s0.readReg64 .x20
  arg1 : sf.readReg64 .x1 = s0.readReg64 .x1
  arg2 : sf.readReg64 .x2 = s0.readReg64 .x2

theorem heapU8PushRegs_prefix {s0 sm sf : State} (h : HeapU8PushRegs sm sf)
    (h20 : sm.readReg64 .x20 = s0.readReg64 .x20)
    (h23 : sm.readReg64 .x23 = s0.readReg64 .x23)
    (h22 : sm.readReg64 .x22 = s0.readReg64 .x22) : HeapU8PushRegs s0 sf :=
  ⟨h.suffix.trans h20, h.arg1.trans h23, h.arg2.trans h22⟩

theorem heapU8LoopRegs_trans {s0 sm sf : State}
    (hm : HeapU8LoopRegs s0 sm) (hf : HeapU8LoopRegs sm sf) : HeapU8LoopRegs s0 sf :=
  ⟨hf.suffix.trans hm.suffix, hf.arg1.trans hm.arg1, hf.arg2.trans hm.arg2⟩

theorem heapU8LoopRegs_of_push {s0 sf : State} (h : HeapU8PushRegs s0 sf)
    (h1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (h2 : s0.readReg64 .x2 = s0.readReg64 .x22) : HeapU8LoopRegs s0 sf :=
  ⟨h.suffix, h.arg1.trans h1.symm, h.arg2.trans h2.symm⟩

theorem heapU8PushRegs_resume {s0 sm sf : State}
    (hm : HeapU8PushRegs s0 sm) (hf : HeapU8LoopRegs sm sf) : HeapU8PushRegs s0 sf :=
  ⟨hf.suffix.trans hm.suffix, hf.arg1.trans hm.arg1, hf.arg2.trans hm.arg2⟩

/-- After real growth returns, write exactly the already-decoded pending
byte into its new spare slot. The old initialized prefix and ownership token
survive, and the allocator post-environment is reindexed through the actual
stores. The byte is not decoded a second time and the cursor is not advanced. -/
theorem heapVecU8_pending_push [RlpHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (origin s0 : State)
    (value : UInt8) (cursor data tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hroom : bs.length < capacity) (hcap : capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl12.base + 348#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 bs.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if remaining = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp cursor data capacity bs.length remaining ∗
        (MallocngInitBlock J γ).interp data (capacity, bs) ∗
        MallocngPostEnv J γ A tp brkStart b ivs origin s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ heapU8CleanupStable s0 sf ∧
        ProofLib.NonSyscallPreserved s0 sf ∧ HeapU8PushRegs s0 sf ∧
        (Q ⊢ heapU8LoopLocals s0.sp cursor data capacity (bs.length + 1) remaining ∗
          (MallocngInitBlock J γ).interp data (capacity, bs ++ [value.toBitVec]) ∗
          MallocngPostEnv J γ A tp brkStart b ivs origin sf)) := by
  have hpush := SepWP.lift_noSyscalls
    (prog := heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU8_pure_grow_push s0 value cursor data capacity bs.length remaining hb
      hpc hrun hsp hx21 hx24)
  have hpush' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (bs.length + 1) ∧
        heapU8ItemStable ((s0.writeReg64 .x1 (s0.readReg64 .x23)).writeReg64 .x2
          (s0.readReg64 .x22)) sf)
        (heapU8LoopLocals s0.sp cursor data capacity (bs.length + 1) remaining ∗
          pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec])) :=
    SepWP.mono hpush (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hsplit : capacity - bs.length = 1 + (capacity - (bs.length + 1)) := by omega
  have haddr : data + BitVec.ofNat 64 bs.length + 1#64 =
      data + BitVec.ofNat 64 (bs.length + 1) := by bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpush'
    (F := J.Block γ data capacity ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
      MallocngPostEnv J γ A tp brkStart b ivs origin s0))) ?_
  · dsimp only [MallocngInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 1
      (capacity - (bs.length + 1)) (by omega), haddr]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h8f, h21f, hstable⟩, hR⟩
    have hcleanup : heapU8CleanupStable s0 sf := by
      have hs := heapU8CleanupStable_of_item hstable
      simpa [heapU8CleanupStable, MallocngProcPreserved] using hs
    have hregs : sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .fp = s0.readReg64 .fp := by
      rcases hstable with ⟨_, _, _, _, h19, _, _, h23, _, _, _, _, hfp, _⟩
      simpa using And.intro h19 (And.intro h23 hfp)
    have hproc : MallocngProcPreserved s0 sf := hcleanup.2.2.2.2.2.2.2
    have hpushregs : HeapU8PushRegs s0 sf := by
      rcases hstable with ⟨_, _, h1, h2, _, h20, _⟩
      exact ⟨by simpa [Reg.x1, Reg.x2, Reg.x20, State.readReg64_writeReg64] using h20,
        by simpa [Reg.x1, Reg.x2, Reg.x20, State.readReg64_writeReg64] using h1,
        by simpa [Reg.x1, Reg.x2, Reg.x20, State.readReg64_writeReg64] using h2⟩
    refine ⟨h8f, h21f, hregs.1, hregs.2.1, hregs.2.2, hcleanup, hvm, hpushregs, ?_⟩
    have he := heapVecU8_postEnv_resume J γ A tp brkStart b ivs origin s0 sf hproc
      hvm.2.2.1 hvm.2.1
    apply Entails.trans hR
    dsimp only [MallocngInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, List.length_singleton]
    have hframe := sepConj_mono_right
      (P := heapU8LoopLocals s0.sp cursor data capacity (bs.length + 1) remaining ∗
        J.Block γ data capacity ∗ pointsToBytes data bs ∗
        pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec] ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 1))
          (capacity - (bs.length + 1))) he
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
