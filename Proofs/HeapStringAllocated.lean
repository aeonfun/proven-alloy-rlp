module

public import CaseStudies.AlloyRlp.Proofs.HeapStringMalloc
public import CaseStudies.AlloyRlp.Proofs.HeapStringFinish
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Allocate, copy and return from the successful method descriptor. All Rust
instructions are executed, and the allocator's exact terminal OOM is retained. -/
theorem heapString_allocated_return [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (γ : GhostName) (entry s0 : State) (source out tp brkStart : BitVec 64)
    (payload : List UInt8) (total consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hsize : 0 < payload.length ∧ payload.length < 2^63)
    (hreq : payload.length ≤ MallocngMaxAllocSize) (hc : consumed ≤ total)
    (hpc : s0.pc = heapPl10.base + 108#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let J := VerifiedLibraries.Mallocng.Proofs.mallocngIface
    let A := heapMallocngAddrs heapMpl
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes source payload ∗ memRegion out 40 ∗ memRegion s0.sp 16 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (total - consumed)) ∗
        memRegion (s0.sp + 24#64) 8 ∗
        ((s0.sp + 32#64) ↦₆₄ source) ∗
        ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗ heapStringSaved s0.sp entry ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + payload.length < 2^64 ∧
          (Q ⊢ inputBytes source payload ∗
            pointsToBytes out ((heapRecord data.toNat payload.length
              ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec) ∗
            memRegion s0.sp 112 ∗ J.Block γ data payload.length ∗
            pointsToBytes data (payload.map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true payload.length b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl VerifiedLibraries.Mallocng.Proofs.mallocngIface γ tp brkStart payload.length b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl10.base + 136#64) hcl
  have ha := heapString_allocate hAlloc γ s0 source tp brkStart payload.length b ivs hsize hreq
    hpc hrun hsp hcl
  dsimp only at ha
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes source payload ∗ memRegion out 40 ∗ memRegion s0.sp 16 ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (total - consumed)) ∗
      memRegion (s0.sp + 24#64) 8 ∗ heapStringSaved s0.sp entry) ha ?_)
  · sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hspm, h21m, h23m, h19m, h20m, h22m, hfpm,
      h24m, h25m, h26m, h27m, h28m, hvmm, data, h0m, hne, halign, hwrap, haccount, hQ⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have ht := heapString_copy_return_preserved entry sm out data source payload total consumed
      hc (by omega) hne hpcm hrunm hspal hclm h0m (h19m.trans hx19) (h20m.trans hx20)
      h21m h23m (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26)
      (h27m.trans hx27) (h28m.trans hx28) (hvmm.trans hv)
    have ht' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.readReg64 .x0 = 0#64 ∧ sf.sp = sm.sp + 112#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
          (inputBytes source payload ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
            pointsToBytes out ((heapRecord data.toNat payload.length
              ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec) ∗ memRegion sm.sp 112)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost
      ht'
      (F := VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ data payload.length ∗
        MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs heapMpl)
          tp brkStart (mallocngAllocBudget true payload.length b) ivs s0 sm ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hspm, memRegion_split (s0.sp + 24#64) 8 16 (by decide),
        memRegion_split (s0.sp + 24#64 + 8#64) 8 8 (by decide)]
      sep_entail
    · intro sf Pf hpcf hrunf hf
      rcases hf with ⟨⟨hvmf, hret, hspf, hcsf, hprocf⟩, hPf⟩
      refine ⟨hret, by rw [hspf, hspm], hcsf, ?_, data, hne, halign, hwrap, ?_⟩
      · have hp := haccount.1
        unfold MallocngProcPreserved at *
        simp_all
      · apply Entails.trans hPf
        rw [hspm]
        have he := heapVecU8_postEnv_resume VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
          (heapMallocngAddrs heapMpl) tp brkStart (mallocngAllocBudget true payload.length b)
          ivs s0 sm sf hprocf hvmf.2.2.1 hvmf.2.1
        have he' := sepConj_mono_right
          (P := inputBytes source payload)
          (sepConj_mono_right
            (P := pointsToBytes out ((heapRecord data.toNat payload.length
              ⟨payload, payload.length, consumed, 0⟩).map UInt8.toBitVec))
            (sepConj_mono_right (P := memRegion s0.sp 112)
              (sepConj_mono_right (P := VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ data payload.length)
                (sepConj_mono_right (P := pointsToBytes data (payload.map UInt8.toBitVec))
                  (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) he)))))
        exact Entails.trans (by sep_entail) he' 

end CaseStudies.AlloyRlp.Proofs
