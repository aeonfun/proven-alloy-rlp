module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual encoder stock free followed by all epilogue instructions and RET.
Free consumes the original temporary copy; the output stays in the spatial
frame. No OOM outcome or allocator success premise is used. -/
theorem tierCVecU64_encode_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data tp brkStart : BitVec 64) (request : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hlr : s0.readReg64 .lr = nestedPl14.base + 404#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget (data == 0#64) request b
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data request⌝ ∗
        (MallocngFreeableBlock J γ).interp data request ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        wordEncodeSaveSlots s0.sp entry)
      (fun sf Q =>
        sf.readReg64 .x0 = 0#64 ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion (s0.sp + 48#64) 96 ∗
          MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart request b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 404#64) hcl
  refine SepWP.weaken_pre (Entails.refl _) (heapVecU8_seq_frame hcall ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  intro haccount
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := haccount.1
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm
    simp_all
  have h21 : sm.readReg64 .x21 = 0#64 := hcsm.2.2.1.trans hx21
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_return entry sm hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) h21 hvm)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.sp = sm.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion (sm.sp + 48#64) 96)) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
    (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) request b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hpres, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_resume haccount hprocf hpres.2.1, ?_⟩
    apply Entails.trans hR
    rw [hspm]
    have henv := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) request b) ivs s0 sm sf
      hprocf hpres.2.2.1 hpres.2.1
    exact sepConj_mono_right (sepConj_mono_left henv)

end CaseStudies.AlloyRlp.Proofs
