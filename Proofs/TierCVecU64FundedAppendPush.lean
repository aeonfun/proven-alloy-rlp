module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendAfterGrow
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendGrowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The original pending-word store extends the initialized prefix while
retaining the tight16 token and exact current concrete environment. -/
theorem tierCVecU64_append_after_grow_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (s0 : State)
    (out vec value cursor data tp brkStart : BitVec 64)
    (capacity length remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hbytes : bs.length = 8 * length) (hroom : length < capacity)
    (hcap : 8 * capacity < 2^64)
    (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 516#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = value)
    (hx21 : s0.readReg64 .x21 = vec) (hx23 : s0.readReg64 .x23 = out) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec cursor data capacity length remaining ∗
        (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        tierCU64AppendStable ((s0.writeReg64 .x0 out).writeReg64 .x2 vec) sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
          (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs ++ unpack64 value) ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  have hpush := SepWP.lift_noSyscalls
    (prog := nestedPC0.rebase nestedPl0.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_append_grow_push s0 out vec cursor data value capacity length remaining hb
      hpc hrun hsp hx20 hx21 hx22 hx23)
  have hpush' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        tierCU64AppendStable ((s0.writeReg64 .x0 out).writeReg64 .x2 vec) sf)
        (tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) :=
    SepWP.mono hpush (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hsplit : 8 * capacity - bs.length = 8 + (8 * capacity - (bs.length + 8)) := by omega
  have haddr : data + BitVec.ofNat 64 bs.length + 8#64 =
      data + BitVec.ofNat 64 (bs.length + 8) := by bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpush'
    (F := MallocngTightBlock γ data (8 * capacity) 16 ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8)) ∗
      MallocngEnv mallocngIface γ A tp brkStart b ivs s0))) ?_
  · dsimp only [MallocngInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 8
      (8 * capacity - (bs.length + 8)) (by omega), haddr, hbytes]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h8f, h22f, hstable⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      rcases hstable with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    refine ⟨h8f, h22f, hstable, hvm, ?_⟩
    have he : MallocngEnv mallocngIface γ A tp brkStart b ivs s0 =
        MallocngEnv mallocngIface γ A tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvm.2.2.1, hproc.2.2.1, hproc.2.2.2.1]
    apply Entails.trans hR
    dsimp only [MallocngInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, unpack64_length]
    rw [← pointsTo64_eq_pointsToBytes]
    have hframe := sepConj_mono_right
      (P := tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
        MallocngTightBlock γ data (8 * capacity) 16 ∗ pointsToBytes data bs ∗
        ((data + BitVec.ofNat 64 bs.length) ↦₆₄ value) ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 8))
          (8 * capacity - (bs.length + 8))) (Entails.of_eq he)
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    all_goals rw [hbytes]; sep_entail


end CaseStudies.AlloyRlp.Proofs
