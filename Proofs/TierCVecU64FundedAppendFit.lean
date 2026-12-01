module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPure
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- An arbitrary successfully decoded u64 with available capacity. The actual
parser and store extend the initialized allocation by precisely eight bytes;
all spare bytes, original input and the unchanged allocator budget survive. -/
theorem tierCVecU64_append_item_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (vec p data tp brkStart : BitVec 64) (capacity length : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hbytes : bs.length = 8 * length) (hroom : length < capacity) (hcap : 8 * capacity < 2^64)
    (hwf : (MallocngTightInitBlock γ 16).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    let remaining := ((first :: tail).drop consumed).length
    let stored := bs ++ unpack64 (BitVec.ofNat 64 value)
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf ∧
        ProofLib.NonSyscallPreserved s0 sf ∧
        (MallocngTightInitBlock γ 16).pureWf data (8 * capacity, stored) ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data
            capacity (length + 1) remaining ∗ inputBytes p (first :: tail) ∗
          (MallocngTightInitBlock γ 16).interp data (8 * capacity, stored) ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  dsimp only
  have hi := SepWP.lift_noSyscalls
    (prog := nestedPC0.rebase nestedPl0.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_append_item_of_decode s0 first tail value consumed vec p data capacity length
      ho hroom (by omega) hb hpc hrun hsp hx2 hx8)
  have hi' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).drop consumed).length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf)
        (tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data capacity
            (length + 1) ((first :: tail).drop consumed).length ∗
          inputBytes p (first :: tail) ∗ ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))) :=
    SepWP.mono hi (fun _ _ _ _ hi => ⟨⟨hi.1, hi.2.1⟩, hi.2.2⟩)
  have hsplit : 8 * capacity - bs.length = 8 + (8 * capacity - (bs.length + 8)) := by omega
  have haddr : data + BitVec.ofNat 64 bs.length + 8#64 =
      data + BitVec.ofNat 64 (bs.length + 8) := by bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hi'
    (F := MallocngTightBlock γ data (8 * capacity) 16 ∗ pointsToBytes data bs ∗
      memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8)) ∗
      MallocngEnv mallocngIface γ A tp brkStart b ivs s0))) ?_
  · try dsimp only [MallocngTightInitBlock]
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 8
      (8 * capacity - (bs.length + 8)) (by omega), haddr, hbytes]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h8f, h22f, hstable⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      rcases hstable with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      exact hp
    have hwf' : (MallocngTightInitBlock γ 16).pureWf data
        (8 * capacity, bs ++ unpack64 (BitVec.ofNat 64 value)) :=
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, by simp only [List.length_append, unpack64_length]; omega⟩
    refine ⟨h8f, h22f, hstable, hvm, hwf', Entails.trans hR ?_⟩
    have he : MallocngEnv mallocngIface γ A tp brkStart b ivs s0 =
        MallocngEnv mallocngIface γ A tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvm.2.2.1, hproc.2.2.1, hproc.2.2.2.1]
    try dsimp only [MallocngTightInitBlock]
    rw [pointsToBytes_append]
    simp only [List.length_append, unpack64_length]
    rw [← pointsTo64_eq_pointsToBytes]
    have hframe := sepConj_mono_right
      (P := tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data capacity
          (length + 1) ((first :: tail).drop consumed).length ∗
        inputBytes p (first :: tail) ∗ MallocngTightBlock γ data (8 * capacity) 16 ∗ pointsToBytes data bs ∗
        ((data + BitVec.ofNat 64 bs.length) ↦₆₄ BitVec.ofNat 64 value) ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8))) (Entails.of_eq he)
    refine Entails.trans ?_ (Entails.trans hframe ?_)
    all_goals rw [hbytes]; sep_entail

end CaseStudies.AlloyRlp.Proofs
