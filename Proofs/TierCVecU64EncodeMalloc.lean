module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeSize
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real initial copy malloc, readonly memcpy and arbitrary-word sizing,
reaching the second real stock malloc with exact request and all copy
ownership. Initial OOM is handled by the sole allocator-contract premise;
the pending output call is not assumed successful. -/
theorem tierCVecU64_encode_copy_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (input out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hmax : 8 * values.length ≤ MallocngMaxAllocSize)
    (hencoded : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (8 * values.length))
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length))
    (hx23 : s0.readReg64 .x23 = input)
    (hlr : s0.readReg64 .lr = nestedPl14.base + 88#64)
    (hhigh : wordEncodeHighStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input (u64Slice values) ∗ wordEncodeSaved s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 size ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 size ∧ sf.readReg64 .lr = nestedPl14.base + 240#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable entry sf ∧
        MallocngCallAccounting 16 (MallocngStepBound (8 * values.length) b.peakCount) s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x20 = data ∧
          sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * values.length < 2^64 ∧
          (Q ⊢ J.Block γ data (8 * values.length) ∗
            pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗ inputBytes input (u64Slice values) ∗
            wordEncodeSaved s0.sp entry ∗ memRegion out 40 ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (8 * values.length) b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard (8 * values.length) b.peakCount s0 sf⌝) := by
  dsimp only
  have hreq : (BitVec.ofNat 64 (8 * values.length)).toNat = 8 * values.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hcall := tierCAllocator_malloc_call
    (nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ (BitVec.ofNat 64 (8 * values.length)) tp brkStart b ivs s0
    (by simpa only [hreq] using hmax) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hreq, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 88#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap, haccount⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 values.length := hcsm.2.2.1.trans hx21
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) := hcsm.2.2.2.1.trans hx22
  have h23m : sm.readReg64 .x23 = input := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hhighm : wordEncodeHighStable entry sm := by
    have hprocm := haccount.1
    unfold wordEncodeHighStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  have htail := tierCVecU64_encode_size sm values input (sm.readReg64 .x0) hne hb hencoded hdata
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) rfl h21m h22m h23m hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail
    (F := J.Block γ (sm.readReg64 .x0) (8 * values.length) ∗
      wordEncodeSaved s0.sp entry ∗ memRegion out 40 ∗
      MallocngPostEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngAllocBudget true (8 * values.length) b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h0f, h22f, hlrf, hspf, hfpf, h19f, h20f, h21f, h23f, h24f, hhighf⟩, hR⟩
    have hproc : MallocngProcPreserved sm sf := hhighf.2.2.2.2.2
    have hhigh' : wordEncodeHighStable entry sf := by
      unfold wordEncodeHighStable MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, h22f, hlrf, hspf.trans hspm, hfpf.trans hcsm.2.2.2.2.2.2.2.2.2.2.1,
      h19f.trans (hcsm.1.trans hx19), h21f, h24f, hhigh',
      heapVecU8_callAccounting_resume haccount hproc hvm.2.1,
      sm.readReg64 .x0, h20f, h23f, hdata, halign, hwrap, Entails.trans hR ?_⟩
    have henv := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngAllocBudget true (8 * values.length) b) ivs s0 sm sf hproc hvm.2.2.1 hvm.2.1
    apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left henv)))))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
