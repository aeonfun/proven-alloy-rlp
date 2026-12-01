module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperErrorDispatch
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual stock free of the current u64 allocation, followed by the real
branch, error-result stores and full 112-byte ABI return. The exact free
budget and no-orphan heap post are preserved through the epilogue. -/
theorem tierCVecU64_wrapper_error_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data out tp brkStart : BitVec 64) (capacity index : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (hi : index < 10)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hlr : s0.readReg64 .lr = nestedPl12.base + 88#64)
    (hx19 : s0.readReg64 .x19 = out) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 index)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := mallocngFreeBudget (data == 0#64) (8 * capacity) b
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data (8 * capacity)⌝ ∗
        (MallocngFreeableBlock J γ).interp data (8 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion s0.sp 64 ∗ tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_call
    (nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ data tp brkStart (8 * capacity) b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl12.base + 88#64) hcl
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
  have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 index := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hstable' : heapU64FinishStable entry sm := by
    unfold heapU64FinishStable CalleeSavedPreserved heapU8GrowStable MallocngProcPreserved at *
    simp_all
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_freed_return entry sm out index hi hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) h19m h21m hstable')
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = sm.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion sm.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail)
    (SepWP.frame_sepPost hp' (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm ∗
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
    tp brkStart (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm sf
    hprocf hvmf.2.2.1 hvmf.2.1
  exact Entails.trans (sepConj_mono_right
    (P := memRegion s0.sp 112 ∗ pointsToBytes out
      ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
      pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
    (sepConj_mono_left he)) (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
