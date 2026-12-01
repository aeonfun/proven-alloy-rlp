module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendReturn
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Return transfers exact initialized words, spare ownership and external
RawVec fields without changing the successful allocator history. -/
theorem tierCVecU64_append_allocated_return_tight [RlpTierCHeapPlaced]
    (γ : GhostName) (entry s0 : State) (out vec p data tp brkStart : BitVec 64)
    (capacity length : Nat) (stored : List (BitVec 8)) (bytes : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl0.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 bytes.length) data capacity length 0 ∗
        inputBytes p bytes ∗ memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (MallocngTightInitBlock γ 16).interp data (8 * capacity, stored) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
        memRegion s0.sp 8 ∗ memRegion (s0.sp + 24#64) 24 ∗
        tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16 ∗
          inputBytes p bytes ∗
          (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          (MallocngTightInitBlock γ 16).interp data (8 * capacity, stored) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  dsimp only
  have ht := tierCVecU64_append_success_return entry s0 out hpc hrun hsp hx0
    hx24 hx25 hx26 hx27 hx28 hv
  have ht' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16)) :=
    SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
    (F := inputBytes p bytes ∗ (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((vec + 8#64) ↦₆₄ data) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      (MallocngTightInitBlock γ 16).interp data (8 * capacity, stored) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0))) ?_
  · unfold tierCU64AppendLocals
    apply Entails.trans (sepConj_mono_left
      (sepConj_mono (pointsTo64_entails_memRegion _ _)
        (sepConj_mono_left (pointsTo64_entails_memRegion _ _))))
    rw [memRegion_split s0.sp 8 40 (by decide),
      memRegion_split (s0.sp + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64) 8 24 (by decide)]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, hspf, hcsf, hprocf⟩, hR⟩
    refine ⟨hvm, hspf, hcsf, hprocf, Entails.trans hR ?_⟩
    have he : MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 = MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvm.2.2.1, hprocf.2.2.1, hprocf.2.2.2.1]
    simp only [sepConj_assoc]
    repeat' (first | exact Entails.of_eq he | apply sepConj_mono_right)

end CaseStudies.AlloyRlp.Proofs
