module

public import CaseStudies.AlloyRlp.Proofs.NestedChildRestore
public import CaseStudies.AlloyRlp.Proofs.NestedChildFreeRequest
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real stock free of an erroneous child's owned capacity, followed by the
actual child epilogue and RET. Exact released budget, no-orphan environment,
allocator scratch and all saved registers return; free has no OOM outcome. -/
theorem nestedChild_stock_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hlr : s0.readReg64 .lr = nestedChildPl10.base + 784#64)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedChildSaved s0.sp entry)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion (s0.sp + 80#64) 48 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart capacity b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 784#64) hcl
  refine heapVecU8_seq_frame (F := nestedChildSaved s0.sp entry) hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hstablem, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  intro haccount
  apply SepWP.done hpcm hrunm
  intro _
  have h23m : sm.readReg64 .x23 = entry.readReg64 .x23 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h24m : sm.readReg64 .x24 = entry.readReg64 .x24 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = entry.readReg64 .x25 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h26m : sm.readReg64 .x26 = entry.readReg64 .x26 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2
  have ht := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_restore entry sm true hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp)
      h23m h24m h25m h26m h27m h28m hvm)
  have ht' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧ sf.sp = sm.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion (sm.sp + 80#64) 48)) :=
    SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail)
    (SepWP.frame_sepPost ht' (F :=
      MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvmf, hspf, hcsf, hprocf⟩, hR⟩
  have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
  refine ⟨by simpa only [hspm] using hspf, hcsf, hproc,
    heapVecU8_callAccounting_resume haccount hprocf hvmf.2.1, ?_⟩
  apply Entails.trans hR
  rw [hspm]
  have he := heapVecU8_postEnv_resume J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf hprocf
    hvmf.2.2.1 hvmf.2.1
  exact sepConj_mono_right (sepConj_mono_left he)

end CaseStudies.AlloyRlp.Proofs
