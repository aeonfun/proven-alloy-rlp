module

public import CaseStudies.AlloyRlp.Proofs.NestedChildPure
public import CaseStudies.AlloyRlp.Proofs.NestedChildAllocatorGrowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers the allocating child loop needs across calls. Caller argument
registers are deliberately absent: its actual return-to-loop restores x0
from the saved sret pointer x21. -/
def nestedChildLoopStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem nestedChildLoopStable_trans {s0 sm sf : State}
    (hm : nestedChildLoopStable s0 sm) (hf : nestedChildLoopStable sm sf) :
    nestedChildLoopStable s0 sf := by
  unfold nestedChildLoopStable MallocngProcPreserved at *
  simp_all

theorem nestedChildLoopStable_of_item {s0 sf : State} (hs : nestedChildItemStable s0 sf) :
    nestedChildLoopStable s0 sf := by
  unfold nestedChildLoopStable nestedChildItemStable MallocngProcPreserved at *
  simp_all

/-- After a real growth call, the pending decoded byte is written once.
Initialized prefix, complete spare capacity, allocation token, and no-orphan
post environment all survive the actual store/branch sequence. -/
theorem nestedChild_pending_push [RlpTierCHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (origin s0 : State)
    (value : UInt8) (cursor data tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hroom : bs.length < capacity) (hcap : capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 372#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value.toNat) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if remaining = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor data capacity bs.length remaining ∗
        (MallocngInitBlock J γ).interp data (capacity, bs) ∗
        MallocngPostEnv J γ A tp brkStart b ivs origin s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ProofLib.NonSyscallPreserved s0 sf ∧
        (Q ⊢ heapU8LoopLocals s0.sp cursor data capacity (bs.length + 1) remaining ∗
          (MallocngInitBlock J γ).interp data (capacity, bs ++ [value.toBitVec]) ∗
          MallocngPostEnv J γ A tp brkStart b ivs origin sf)) := by
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_grow_push s0 value cursor data capacity bs.length remaining hb
      hpc hrun hsp hx22 hx20)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        nestedChildItemStable (s0.writeReg64 .x0 (s0.readReg64 .x21)) sf)
        (heapU8LoopLocals s0.sp cursor data capacity (bs.length + 1) remaining ∗
          pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec])) :=
    SepWP.mono hp (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hsplit : capacity - bs.length = 1 + (capacity - (bs.length + 1)) := by omega
  have haddr : data + BitVec.ofNat 64 bs.length + 1#64 =
      data + BitVec.ofNat 64 (bs.length + 1) := by bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hp'
    (F := J.Block γ data capacity ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
      MallocngPostEnv J γ A tp brkStart b ivs origin s0))) ?_
  · dsimp only [MallocngInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 1
      (capacity - (bs.length + 1)) (by omega), haddr]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h8f, h22f, hstable⟩, hR⟩
    have hloop : nestedChildLoopStable s0 sf := by
      have hs := nestedChildLoopStable_of_item hstable
      simpa [nestedChildLoopStable, MallocngProcPreserved] using hs
    have h0 : sf.readReg64 .x0 = s0.readReg64 .x21 := by
      have hs := hstable.2.1
      simpa using hs
    have hproc : MallocngProcPreserved s0 sf := hloop.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨h8f, h22f, h0, hloop, hvm, ?_⟩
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
