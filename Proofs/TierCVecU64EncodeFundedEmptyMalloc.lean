module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodePure
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFundedCall
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual funded one-byte allocation and every empty-list encoding/result/return instruction. -/
theorem tierCVecU64_encode_empty_funded_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = 1#64)
    (hx19 : s0.readReg64 .x19 = out) (hx21 : s0.readReg64 .x21 = 0#64)
    (hx22 : s0.readReg64 .x22 = 1#64) (hx24 : s0.readReg64 .x24 = 0#64)
    (hlr : s0.readReg64 .lr = nestedPl14.base + 240#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        wordEncodeSaved s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ memRegion s0.sp 144 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecU64Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [0xc0#8] ∗ mallocngIface.Block γ data 1 ∗
            MallocngPostEnv mallocngIface γ A tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hcall := tierCAllocator_malloc_funded_call
    (nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit s0 γ tp brkStart b ivs 1 n.requestPositive (by rw [hx0]; rfl)
    hpc hrun hsp hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 240#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨roots, hspm, hcsm, hprocm, _, _, _, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨⟨hdata, halign, hwrap48, _⟩, hno⟩
  have hwrap : (sm.readReg64 .x0).toNat + 1 < 2^64 := by omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have h19m : sm.readReg64 .x19 = out := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = 0#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h22m : sm.readReg64 .x22 = 1#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h24m : sm.readReg64 .x24 = 0#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_empty_return entry sm out (sm.readReg64 .x0) hdata hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) rfl h19m h21m h22m h24m hvm)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = sm.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion sm.sp 144 ∗ pointsToBytes out
          ((heapRecord (sm.readReg64 .x0).toNat 1 (encodeVecU64Result [])).map UInt8.toBitVec) ∗
          pointsToBytes (sm.readReg64 .x0) [0xc0#8])) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
    (F := mallocngIface.Block γ (sm.readReg64 .x0) 1 ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true 1 b) roots sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_
    (by wp_close_oom_default)
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hpres, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      sm.readReg64 .x0, hdata, halign, hwrap, Entails.trans hR ?_⟩
    have henv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true 1 b) roots sm ⊢
        MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true 1 b) ivs s0 sf := by
      rw [heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true 1 b) roots sm sf hprocf hpres.2.2.1]
      apply Entails.sepExists_right roots
      apply Entails.pure_right (by simpa only [MallocngNoOrphanMappings, hpres.2.1] using hno)
      exact Entails.refl _
    rw [hspm]
    simp only [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left henv))))

end CaseStudies.AlloyRlp.Proofs
