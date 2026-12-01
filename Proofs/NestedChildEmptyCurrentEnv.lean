module

public import CaseStudies.AlloyRlp.Proofs.NestedChildEmpty
public import CaseStudies.AlloyRlp.Proofs.NestedChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real empty child returns its typed dangling pointer, complete scratch,
advanced bounded cursor and unchanged allocator environment without allocation. -/
theorem nestedChild_empty_current_env [RlpTierCHeapPlaced] (J : MallocngIface) (γ : GhostName)
    (s0 : State) (suffix : List UInt8)
    (p out slice tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : suffix.length + 1 < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (suffix.length + 1)) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 224#64) 224 ∗
          nestedChildOk out 1#64 0 0 ∗ (slice ↦₆₄ (p + 1#64)) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          MallocngEnv J γ A tp brkStart b ivs sf ∗
          stackFrameAt (s0.sp - 224#64) mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_empty s0 suffix p out slice hb hpc hrun hsp hx0 hx1)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildOk out 1#64 0 0 ∗ (slice ↦₆₄ (p + 1#64)) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 224#64) 96 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ?_ ?_
  · rw [memRegion_split_sub s0.sp 224 96 128]
    sep_entail
  · intro sf hpcf hrunf hret
    rcases hret with ⟨hvmf, hspf, hcsf, hprocf⟩
    refine SepWP.done hpcf hrunf ⟨hvmf, hspf, hcsf, hprocf, ?_⟩
    have he : MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 = MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs sf := by
      unfold MallocngEnv
      rw [hvmf.2.2.1, hprocf.2.2.1, hprocf.2.2.2.1]
    exact Entails.trans (by rw [memRegion_split_sub s0.sp 224 96 128]; sep_entail)
      (Entails.trans (sepConj_mono_right (P := inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 224#64) 224 ∗
        nestedChildOk out 1#64 0 0 ∗ (slice ↦₆₄ (p + 1#64)) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes) (Entails.of_eq he)) (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
