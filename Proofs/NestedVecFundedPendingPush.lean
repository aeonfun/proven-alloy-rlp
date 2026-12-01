module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopLocals
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedGrowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact initialized Rust descriptor insertion after actual outer growth.
The whole prefix, spare rows, allocation token and no-orphan heap survive. -/
theorem nestedVec_pending_push_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (s0 : State)
    (values : List UInt8) (a : TierCAllocation) (p data tp brkStart : BitVec 64)
    (capacity used remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hlen : bs.length = 24 * used)
    (hwf : (MallocngTightInitBlock γ 16).pureWf data (24 * capacity, bs))
    (hroom : used < capacity) (hcap : 24 * capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 used)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p data capacity used remaining ∗
        (MallocngTightInitBlock γ 16).interp data (24 * capacity, bs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (used + 1) ∧
        nestedVecPushStable s0 sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (MallocngTightInitBlock γ 16).pureWf data
          (24 * capacity, bs ++ nestedDecodedRustBytes [(values, a)]) ∧
        (Q ⊢ nestedVecLoopLocals s0.sp p data capacity (used + 1) remaining ∗
          (MallocngTightInitBlock γ 16).interp data
            (24 * capacity, bs ++ nestedDecodedRustBytes [(values, a)]) ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_push s0 data a.data used remaining a.capacity values.length hb
      hpc hrun hsp hx20 hx23 hx24 hx25 hx26)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (used + 1) ∧ nestedVecPushStable s0 sf)
        (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
          ((data + BitVec.ofNat 64 (24 * used)) ↦₆₄ BitVec.ofNat 64 a.capacity) ∗
          ((data + BitVec.ofNat 64 (24 * used) + 8#64) ↦₆₄ a.data) ∗
          ((data + BitVec.ofNat 64 (24 * used) + 16#64) ↦₆₄ BitVec.ofNat 64 values.length))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  let row := data + BitVec.ofNat 64 (24 * used)
  have hsplit : 24 * capacity - bs.length = 24 + (24 * capacity - (bs.length + 24)) := by omega
  have haddr : row + 24#64 = data + BitVec.ofNat 64 (bs.length + 24) := by dsimp [row]; rw [hlen]; bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hp'
    (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 32#64) ↦₆₄ p) ∗
      MallocngTightBlock γ data (24 * capacity) 16 ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 24)) (24 * capacity - (bs.length + 24)) ∗
      MallocngEnv mallocngIface γ A tp brkStart b ivs s0))) ?_
  · dsimp only [MallocngTightInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 24
      (24 * capacity - (bs.length + 24)) (by omega), hlen, haddr]
    unfold nestedVecLoopLocals
    have hf := pointsTo64_entails_memRegion (s0.sp + 24#64) (BitVec.ofNat 64 used)
    rw [hlen]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hf))))
    try dsimp only [row]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h24f, hstable⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := hstable.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨h24f, hstable, hvm,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, by
        simp only [List.length_append, nestedDecodedRustBytes_length, List.length_cons, List.length_nil]
        omega⟩, Entails.trans hR ?_⟩
    have he : MallocngEnv mallocngIface γ A tp brkStart b ivs s0 =
        MallocngEnv mallocngIface γ A tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvm.2.2.1, hproc.2.2.1, hproc.2.2.2.1]
    have hrowbytes :
        (row ↦₆₄ BitVec.ofNat 64 a.capacity) ∗ ((row + 8#64) ↦₆₄ a.data) ∗
          ((row + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) =
        pointsToBytes row (nestedDecodedRustBytes [(values, a)]) := by
      simpa only [List.map_cons, List.map_nil, nestedVecRowsOf, List.zip_cons_cons,
        List.zip_nil_right, nestedVecRustRows, sepConj_emp] using
        nestedVecRustRows_bytes row [(values, a)]
    dsimp only [MallocngTightInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, nestedDecodedRustBytes_length, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.mul_one]
    have hframe := sepConj_mono_right
      (P := nestedVecLoopLocals s0.sp p data capacity (used + 1) remaining ∗
        MallocngTightBlock γ data (24 * capacity) 16 ∗ pointsToBytes data bs ∗
        pointsToBytes row (nestedDecodedRustBytes [(values, a)]) ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 24)) (24 * capacity - (bs.length + 24))) (Entails.of_eq he)
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    · rw [← hrowbytes]
      unfold nestedVecLoopLocals row
      sep_entail
    · rw [hlen]
      try dsimp only [row]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
