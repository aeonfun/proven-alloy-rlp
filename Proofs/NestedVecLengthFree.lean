module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthCleanupPure
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real stock free for one copied child, followed by the actual traversal
resume. The owned child is consumed and the exact released budget/heap and
no-orphan postcondition are retained; free has no terminal-OOM outcome. -/
theorem nestedVec_length_child_free [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (data cursor tp brkStart : BitVec 64) (capacity remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 remaining)
    (hx22 : s0.readReg64 .x22 = cursor)
    (hlr : s0.readReg64 .lr = nestedPl18.base + 204#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget (data == 0#64) capacity b
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if remaining = 1 then 208#64 else 188#64)) s0
      (⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x21 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x22 = cursor + 24#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        nestedLengthHighStable s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC18.rebase nestedPl18.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart capacity b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl18.base + 204#64) hcl
  refine heapVecU8_seq_frame (F := emp) hcall ?_ |>.weaken_pre (by sep_entail)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hstablem, hQ⟩
  apply SepWP.weaken_pre (by simpa only [sepConj_emp] using hQ)
  apply SepWP.pure_elim
  intro haccount
  apply SepWP.done hpcm hrunm
  intro hclm
  have hpure := SepWP.lift_noSyscalls
    (prog := nestedPC18.rebase nestedPl18.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_length_child_free_resume sm cursor remaining hpos hb hpcm hrunm
      (hcsm.2.2.1.trans hx21) (hcsm.2.2.2.1.trans hx22))
  have hpure' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x22 = cursor + 24#64 ∧
        sf.sp = sm.sp ∧ sf.readReg64 .fp = sm.readReg64 .fp ∧
        sf.readReg64 .x19 = sm.readReg64 .x19 ∧ sf.readReg64 .x20 = sm.readReg64 .x20 ∧
        nestedLengthHighStable sm sf) emp) :=
    SepWP.mono hpure (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail) (SepWP.frame_sepPost hpure'
    (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvm, h21f, h22f, hspf, hfpf, h19f, h20f, hhighf⟩, hR⟩
  have hprocf : MallocngProcPreserved sm sf := hhighf.2.2.2.2.2.2.2
  have hhigh : nestedLengthHighStable s0 sf := by
    unfold nestedLengthHighStable heapU8GrowStable MallocngProcPreserved at *
    simp_all
  refine ⟨h21f, h22f, hspf.trans hspm, ?_, h19f.trans hcsm.1,
    h20f.trans hcsm.2.1, hhigh, heapVecU8_callAccounting_resume haccount hprocf hvm.2.1, ?_⟩
  · unfold CalleeSavedPreserved at hcsm
    simp_all
  · apply Entails.trans hR
    simp only [emp_sepConj]
    have henv := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf
      hprocf hvm.2.2.1 hvm.2.1
    exact sepConj_mono_left henv

end CaseStudies.AlloyRlp.Proofs
