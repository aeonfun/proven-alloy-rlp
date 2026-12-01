module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Whole actual post-growth insertion, with the full RawVec/cursor layout.
The two MOVs restore the Rust Result and vector pointers before the store. -/
theorem pure_tierCVecU64_append_grow_push [RlpTierCHeapPlaced] (s0 : State)
    (out vec cursor data value : BitVec 64) (capacity length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 516#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = value)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx23 : s0.readReg64 .x23 = out) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec cursor data capacity length remaining ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        tierCU64AppendStable ((s0.writeReg64 .x0 out).writeReg64 .x2 vec) sf)
        (tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) := by
  have ht := pure_tierCVecU64_append_after_grow s0 out vec data value length remaining hb
    hpc hrun hsp hx20 hx21 hx22 hx23
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
    (F := ((s0.sp + 8#64) ↦₆₄ cursor) ∗ (vec ↦₆₄ BitVec.ofNat 64 capacity)))) ?_
  · unfold tierCU64AppendLocals
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨⟨h0, h2, h8, h22, hsp, hcs, hproc⟩, hQ⟩
    refine ⟨⟨h8, h22, ?_⟩, Entails.trans hQ ?_⟩
    · simp only [tierCU64AppendStable, CalleeSavedPreserved, MallocngProcPreserved] at *
      simp_all
    · unfold tierCU64AppendLocals
      sep_entail

/-- Store the pending word after actual growth, extending the initialized
prefix by its exact eight little-endian bytes. Spare bytes, the block token
and the allocator's post-environment survive the store and loop branch. -/
theorem tierCVecU64_append_after_grow_owned [RlpTierCHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (origin s0 : State)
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
        (MallocngInitBlock J γ).interp data (8 * capacity, bs) ∗
        MallocngPostEnv J γ A tp brkStart b ivs origin s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        tierCU64AppendStable ((s0.writeReg64 .x0 out).writeReg64 .x2 vec) sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
          (MallocngInitBlock J γ).interp data (8 * capacity, bs ++ unpack64 value) ∗
          MallocngPostEnv J γ A tp brkStart b ivs origin sf)) := by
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
    (F := J.Block γ data (8 * capacity) ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8)) ∗
      MallocngPostEnv J γ A tp brkStart b ivs origin s0))) ?_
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
    have he := heapVecU8_postEnv_resume J γ A tp brkStart b ivs origin s0 sf hproc
      hvm.2.2.1 hvm.2.1
    apply Entails.trans hR
    dsimp only [MallocngInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, unpack64_length]
    rw [← pointsTo64_eq_pointsToBytes]
    have hframe := sepConj_mono_right
      (P := tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
        J.Block γ data (8 * capacity) ∗ pointsToBytes data bs ∗
        ((data + BitVec.ofNat 64 bs.length) ↦₆₄ value) ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 8))
          (8 * capacity - (bs.length + 8))) he
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    all_goals rw [hbytes]; sep_entail

end CaseStudies.AlloyRlp.Proofs
