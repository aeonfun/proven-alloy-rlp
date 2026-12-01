module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Final real stock free of the outer descriptor allocation, followed by all
actual error-result stores and the full160-byte ABI return. The exact free
budget and no-orphan heap post are preserved through the epilogue. -/
theorem nestedVec_error_outer_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data out tp brkStart : BitVec 64) (capacity index : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (hi : index < 10)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hlr : s0.readReg64 .lr = nestedPl13.base + 292#64)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := mallocngFreeBudget (data == 0#64) (24 * capacity) b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data (24 * capacity)⌝ ∗
        (MallocngFreeableBlock J γ).interp data (24 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion s0.sp 80 ∗ nestedVecSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart (24 * capacity) b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 292#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hstablem, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  intro haccount
  apply SepWP.done hpcm hrunm
  intro _
  have h19m : sm.readReg64 .x19 = out := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = BitVec.ofNat 64 index := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_return entry sm out index hi hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) h19m h23m h27m h28m hvecm)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = sm.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion sm.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail)
    (SepWP.frame_sepPost hp' (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) (24 * capacity) b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hR⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2
  have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
  refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
    heapVecU8_callAccounting_resume haccount hprocf hvmf.2.1, ?_⟩
  apply Entails.trans hR
  rw [hspm]
  have he := heapVecU8_postEnv_resume J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    tp brkStart (mallocngFreeBudget (data == 0#64) (24 * capacity) b) ivs s0 sm sf
    hprocf hvmf.2.2.1 hvmf.2.1
  exact Entails.trans (sepConj_mono_right
    (P := memRegion s0.sp 160 ∗ pointsToBytes out
      ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
      pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
    (sepConj_mono_left he)) (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
