module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual one-byte output malloc, all empty-list encoding/result stores and
RET. The exact terminal stock OOM is retained, never assumed away. -/
theorem nestedVec_encode_empty_malloc_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out copy tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = 1#64)
    (hx19 : s0.readReg64 .x19 = out) (hx21 : s0.readReg64 .x21 = 1#64)
    (hx23 : s0.readReg64 .x23 = 0#64) (hx24 : s0.readReg64 .x24 = copy)
    (hx25 : s0.readReg64 .x25 = copy)
    (hlr : s0.readReg64 .lr = nestedPl15.base + 248#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedEncodeCopiedSaved s0.sp entry copy 0 ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 1 < 2^64 ∧
          (Q ⊢ memRegion s0.sp 176 ∗
            pointsToBytes out ((heapRecord data.toNat 1 (encodeVecVecU8Result [])).map UInt8.toBitVec) ∗
            pointsToBytes data [0xc0#8] ∗ J.Block γ data 1 ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := tierCAllocator_malloc_call
    (nestedPC15.rebase nestedPl15.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ 1#64 tp brkStart b ivs s0 (by decide) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 248#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap, haccount⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h19m : sm.readReg64 .x19 = out := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = 1#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = 0#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h24m : sm.readReg64 .x24 = copy := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = copy := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedVec_encode_empty_write_return entry sm out (sm.readReg64 .x0) copy hdata
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm rfl
    h19m h21m h23m h24m h25m hvm
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail
    (F := J.Block γ (sm.readReg64 .x0) 1 ∗
      MallocngPostEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngAllocBudget true 1 b) ivs s0 sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_
    (by wp_close_oom_default)
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hpres, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hprocm := haccount.1
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      sm.readReg64 .x0, hdata, halign, hwrap, Entails.trans hR ?_⟩
    have henv := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngAllocBudget true 1 b) ivs s0 sm sf hprocf hpres.2.2.1 hpres.2.1
    rw [hspm]
    simp only [sepConj_assoc]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left henv))))

end CaseStudies.AlloyRlp.Proofs
