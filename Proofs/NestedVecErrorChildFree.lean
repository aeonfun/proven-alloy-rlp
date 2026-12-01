module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorCleanup
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One real stock child free and the actual outer-decoder traversal resume.
All allocator accounting and no-orphan ownership are returned exactly; the
freed capacity may exceed its initialized length. Free has no OOM outcome. -/
theorem nestedVec_error_child_free [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (data cursor tp brkStart : BitVec 64) (capacity remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 remaining)
    (hx21 : s0.readReg64 .x21 = cursor)
    (hlr : s0.readReg64 .lr = nestedPl13.base + 524#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := mallocngFreeBudget (data == 0#64) capacity b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 1 then 276#64 else 508#64)) s0
      (⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = cursor + 24#64 ∧ nestedDecodeCleanupStable s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart capacity b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 524#64) hcl
  refine heapVecU8_seq_frame (F := emp) hcall ?_ |>.weaken_pre (by sep_entail)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hstablem, hQ⟩
  apply SepWP.weaken_pre (by simpa only [sepConj_emp] using hQ)
  apply SepWP.pure_elim
  intro haccount
  apply SepWP.done hpcm hrunm
  intro _
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 remaining := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = cursor := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_child_free_resume sm cursor remaining hpos hb hpcm hrunm h24m h21m)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = cursor + 24#64 ∧ nestedDecodeCleanupStable sm sf) emp) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail) (SepWP.frame_sepPost hp'
    (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvmf, h24f, h21f, hstablef⟩, hR⟩
  have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2.2.2
  have hstable : nestedDecodeCleanupStable s0 sf := by
    unfold nestedDecodeCleanupStable CalleeSavedPreserved heapU8GrowStable MallocngProcPreserved at *
    simp_all
  refine ⟨h24f, h21f, hstable, heapVecU8_callAccounting_resume haccount hprocf hvmf.2.1, ?_⟩
  apply Entails.trans hR
  simp only [emp_sepConj]
  exact sepConj_mono_left (heapVecU8_postEnv_resume J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf
    hprocf hvmf.2.2.1 hvmf.2.1)

end CaseStudies.AlloyRlp.Proofs
