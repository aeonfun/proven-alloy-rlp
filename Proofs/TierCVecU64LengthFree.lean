module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthPure
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- After the real length pass, stock free consumes the owned input copy.
The following instructions compute the exact list length, restore the full
48-byte saved frame, and return. Free cannot terminate in OOM. -/
theorem tierCVecU64_length_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data tp brkStart : BitVec 64) (request payload : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : payload < 2^64)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 payload)
    (hlr : s0.readReg64 .lr = nestedPl17.base + 152#64)
    (hstable : tierCWordLengthEntryStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget (data == 0#64) request b
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data request⌝ ∗
        (MallocngFreeableBlock J γ).interp data request ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        tierCWordLengthSaved s0.sp entry)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 48 ∗
          MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart request b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl17.base + 152#64) hcl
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
  have hentrym : tierCWordLengthEntryStable entry sm := by
    unfold tierCWordLengthEntryStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  rcases hentrym with ⟨h23, h24, h25, h26, h27, h28, hv, _⟩
  have h21 : sm.readReg64 .x21 = BitVec.ofNat 64 payload := hcsm.2.2.1.trans hx21
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_return entry sm payload hb hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) h21 h23 h24 h25 h26 h27 h28 hv)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion sm.sp 48)) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
    (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) request b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_resume haccount hprocf hvm.2.1, ?_⟩
    apply Entails.trans hR
    rw [hspm]
    have henv := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) request b) ivs s0 sm sf
      hprocf hvm.2.2.1 hvm.2.1
    exact sepConj_mono_right (sepConj_mono_left henv)

end CaseStudies.AlloyRlp.Proofs
