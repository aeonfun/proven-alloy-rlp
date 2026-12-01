module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeResume
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual malloc call and the complete encoder continuation. The only
allocator premise is the reviewed placement-indexed bundle. The normal
outcome retains the token, initialized bytes, budget and mapping witness;
terminal OOM retains exactly malloc's upstream condition. -/
theorem heapBytesEncode_malloc_resume [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (entry s0 : State) (bytes : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : bytes.length < 2^59)
    (hreq : (encodeBytes bytes).length ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hspa : entry.spAligned = true)
    (hregs : heapBytesEncodeEntryRegs entry s0 p out bytes.length (encodeBytes bytes).length)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (encodeBytes bytes).length)
    (hlr : s0.readReg64 .lr = heapPl13.base + 104#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let request := (encodeBytes bytes).length
    SepWP (heapPC13.rebase heapPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes p bytes ∗ memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ data.toNat + request < 2^64 ∧
          (Q ⊢ (inputBytes p bytes ∗ heapBytesEncodeRecord out data request request ∗
              pointsToBytes data ((encodeBytes bytes).map UInt8.toBitVec) ∗
              memRegion (entry.sp - 112#64) 112) ∗
            J.Block γ data request ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true request b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard request b.peakCount s0 sf⌝) := by
  dsimp only
  have hbound := heapBytesEncode_length_bound bytes (by omega)
  have hv : (BitVec.ofNat 64 (encodeBytes bytes).length).toNat =
      (encodeBytes bytes).length := by bv_arith
  have hsp : s0.spAligned = true := by
    unfold State.spAligned at *
    rw [hregs.1]
    bv_arith
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := heapVecU8_malloc_cross hAlloc γ
    (heapPC13.rebase heapPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (BitVec.ofNat 64 (encodeBytes bytes).length, s0.sp, tp, brkStart, b, ivs))
    (F := inputBytes p bytes ∗ memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hcl, hx0,
      SizeT, SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa only [hv] using hreq)]
    simp only [hv, sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hproc := haccount.1
    have hstable : heapBytesEncodeStable entry sm := by
      unfold heapBytesEncodeStable heapBytesEncodeEntryRegs CalleeSavedPreserved
        MallocngProcPreserved at *
      simp_all
    have h19 : sm.readReg64 .x19 = out := hcsm.1.trans hregs.2.2.1
    have h20 : sm.readReg64 .x20 = BitVec.ofNat 64 bytes.length :=
      hcsm.2.1.trans hregs.2.2.2.1
    have h21 : sm.readReg64 .x21 = p := hcsm.2.2.1.trans hregs.2.2.2.2.1
    have h22 : sm.readReg64 .x22 = BitVec.ofNat 64 (encodeBytes bytes).length :=
      hcsm.2.2.2.1.trans hregs.2.2.2.2.2.1
    have hfp : sm.readReg64 .fp = sm.sp + 32#64 := by
      rw [hcsm.2.2.2.2.2.2.2.2.2.2.1, hregs.2.1, hspm, hregs.1]
      bv_arith
    have hepi := heapBytesEncode_resume entry sm bytes p out (sm.readReg64 .x0)
      hb hne (hpcm.trans hlr) hrunm hspa (hspm.trans hregs.1) hfp hclm
      rfl h19 h20 h21 h22 hstable
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
          (inputBytes p bytes ∗
            heapBytesEncodeRecord out (sm.readReg64 .x0) (encodeBytes bytes).length
              (encodeBytes bytes).length ∗
            pointsToBytes (sm.readReg64 .x0) ((encodeBytes bytes).map UInt8.toBitVec) ∗
            memRegion (entry.sp - 112#64) 112)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := J.Block γ (sm.readReg64 .x0) (encodeBytes bytes).length ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart (mallocngAllocBudget true (encodeBytes bytes).length b) ivs s0 sm ∗
          stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      sep_entail
    · intro sf Pf _ _ hpost
      rcases hpost with ⟨⟨hvm, hret, hspf, hcsf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        unfold heapBytesEncodeStable MallocngProcPreserved at *
        simp_all
      refine ⟨hret, hspf, hcsf, hprocf, sm.readReg64 .x0, hne, hwrap, ?_⟩
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart (mallocngAllocBudget true (encodeBytes bytes).length b) ivs s0 sm sf
        htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := inputBytes p bytes ∗
          heapBytesEncodeRecord out (sm.readReg64 .x0) (encodeBytes bytes).length
            (encodeBytes bytes).length ∗
          pointsToBytes (sm.readReg64 .x0) ((encodeBytes bytes).map UInt8.toBitVec) ∗
          memRegion (entry.sp - 112#64) 112)
        (sepConj_mono_right (P := J.Block γ (sm.readReg64 .x0) (encodeBytes bytes).length)
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid
      (F := inputBytes p bytes ∗ memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hreq, hv,
        sepConj_assoc] using hm)

end CaseStudies.AlloyRlp.Proofs
