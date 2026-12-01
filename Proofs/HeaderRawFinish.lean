module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocResume
public import CaseStudies.AlloyRlp.Proofs.HeaderRawReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorInvoke
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorResume
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- The actual successful output-allocation return, complete conversion
loop, and temporary-free request. Every descriptor is converted; the
temporary is retained until the real free call consumes its ownership. -/
theorem raw_output_convert [RlpRawPlaced] (s0 : State)
    (input temp data : BitVec 64) (spans : List (Nat × Nat))
    (hne : spans ≠ []) (hb : 16 * spans.length < 2^64)
    (hn : data ≠ 0#64) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = temp)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 spans.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hpc : s0.pc = rawPl16.base + 1596#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 21) s0
      (rawSliceDescriptors temp input spans ∗ memRegion data (16 * spans.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = temp ∧
        sf.readReg64 .x19 = s0.readReg64 .x27 ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .x21 = s0.readReg64 .x26 - s0.readReg64 .x23 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 spans.length ∧
        sf.readReg64 .x29 = s0.readReg64 .x29 ∧
        sf.readReg64 .lr = rawPl16.base + 1672#64 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (rawSliceDescriptors temp input spans ∗ rawSpanDescriptors data spans)) := by
  refine SepWP.bind_sepPost (raw_output_after_malloc s0 data hn hx0 hpc hrun)
    (F := rawSliceDescriptors temp input spans ∗ memRegion data (16 * spans.length)) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have h8m : sm.readReg64 .x8 = data + 8#64 := by simp_all
  have h9m : sm.readReg64 .x9 = temp + 8#64 := by simp_all
  have h10m : sm.readReg64 .x10 = BitVec.ofNat 64 spans.length := by simp_all
  have h25m : sm.readReg64 .x25 = input := by simp_all
  refine SepWP.bind_sepPost
    (raw_convert_loop spans input temp data sm hne hb h8m h9m h10m h25m hpcm hrunm)
    (F := emp) (by sep_entail) ?_
  intro sn hpcn hrunn hnregs
  have hncount : spans.length ≠ 0 := fun he => hne (List.eq_nil_of_length_eq_zero he)
  have h24n : sn.readReg64 .x24 ≠ 0#64 := by
    have he : sn.readReg64 .x24 = BitVec.ofNat 64 spans.length := by
      unfold rawConvertStable at hnregs; simp_all
    rw [he]
    bv_arith
  refine SepWP.done_sepPost (raw_free_request sn h24n hpcn hrunn)
    (F := rawSliceDescriptors temp input spans ∗ rawSpanDescriptors data spans)
    (by sep_entail) ?_ (by sep_entail)
  intro sf _ _ hf
  simp only [rawConvertStable, MallocngProcPreserved] at hnregs hm hf ⊢
  simp_all

/-- After actual free returns, prepare the successful list record and execute
the shared stores and epilogue through RET, restoring the exact caller ABI. -/
theorem raw_success_return [RlpRawPlaced] (entry s0 : State) (out data : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 consumed)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 1672#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 656#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((rawRecord data.toNat spans.length
          {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
          memRegion s0.sp 656)) := by
  refine SepWP.bind_sepPost (raw_after_free s0 hpc hrun)
    (F := memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have hspm : sm.sp = s0.sp := hm.1
  have h2m : sm.readReg64 .x2 = out := by simp_all
  have h8m : sm.readReg64 .x8 = BitVec.ofNat 64 0 := by simp_all
  have h9m : sm.readReg64 .x9 = BitVec.ofNat 64 spans.length := by simp_all
  have h10m : sm.readReg64 .x10 = BitVec.ofNat 64 0 := by simp_all
  have h11m : sm.readReg64 .x11 = BitVec.ofNat 64 1 := by simp_all
  have h20m : sm.readReg64 .x20 = data := by simp_all
  have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 consumed := by simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := by simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by simp_all
  have hspal : (sm.sp &&& 15#64 == 0#64) = true := by rw [hspm]; exact hsp
  refine SepWP.done_sepPost
    (raw_return entry sm out data spans.length
      {kind := 1, length := spans.length, spans, consumed} (by change 0 < 2^32; decide)
      h2m h8m h9m h10m h11m h20m h21m h22m hvm hspal hpcm hrunm)
    (F := emp) (by rw [hspm]; sep_entail) ?_ (by rw [hspm]; sep_entail)
  intro sf _ _ ⟨hret, hspf, hcsf, hprocf⟩
  simp only [MallocngProcPreserved] at hm hprocf ⊢
  simp_all

/-- Actual temporary free followed by the complete successful wrapper return.
The allocator premise supplies free; record stores, frame restoration and
RET are proved from the decoder's machine code. -/
theorem raw_free_finish [RlpRawPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (temp out data tp brkStart : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (htemp : temp ≠ 0#64) (ha : 16 ∣ temp.toNat)
    (hb : temp.toNat + 16 * spans.length < 2^64)
    (hx0 : s0.readReg64 .x0 = temp) (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 consumed)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hpc : s0.pc = rawMpl.base 21) (hrun : s0.status = .Running)
    (hlr : s0.readReg64 .lr = rawPl16.base + 1672#64)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((J.Block γ temp (16 * spans.length) ∗ memRegion temp (16 * spans.length) ∗
        MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 656#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢
          (pointsToBytes out ((rawRecord data.toNat spans.length
            {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
            memRegion s0.sp 656) ∗
          MallocngPostEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart
            (mallocngFreeBudget false (16 * spans.length) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  have hcall := raw_allocator_free_call hAlloc γ temp tp brkStart (16 * spans.length)
    b ivs s0 hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := rawPl16.base + 1672#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall
    (F := memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry) ?_)
  · simp only [htemp, ↓reduceIte]
    simp only [sepConj_assoc]
    apply Entails.pure_right ⟨ha, hb⟩
    sep_entail
  · intro sm Q hpcm hrunm ⟨hspm, hcsm, hprocm, hQ⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    intro haccount
    have h19m : sm.readReg64 .x19 = out := hcsm.1.trans hx19
    have h20m : sm.readReg64 .x20 = data := hcsm.2.1.trans hx20
    have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 consumed := hcsm.2.2.1.trans hx21
    have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := hcsm.2.2.2.1.trans hx22
    have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry :=
      hcsm.2.2.2.2.2.2.2.2.2.2.2.trans hv
    have hspal : (sm.sp &&& 15#64 == 0#64) = true := by
      rw [hspm]; exact hsp
    have htail := SepWP.lift_noSyscalls
      (prog := rawPC16.rebase rawPl16.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (raw_success_return entry sm out data spans consumed h19m h20m h21m h22m hvm
        hspal hpcm hrunm)
    have htail' : SepWP _ _ _ _ (sepPost (fun sf =>
        ProofLib.NonSyscallPreserved sm sf ∧ _)
        (pointsToBytes out ((rawRecord data.toNat spans.length
          {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
          memRegion sm.sp 656)) :=
      SepWP.mono htail (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
      (F := MallocngPostEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngFreeBudget false (16 * spans.length) b) ivs s0 sm ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_
    · simp only [show (temp == 0#64) = false by simp [htemp], hspm]
      sep_entail
    · intro sf T _ _ ⟨⟨hvt, hret, hspf, hcsf, hprocf⟩, hT⟩
      refine ⟨hret, by rw [hspf, hspm], hcsf, ?_, Entails.trans hT ?_⟩
      · unfold MallocngProcPreserved at *; simp_all
      · have he := heapVecU8_postEnv_resume J γ (rawAllocatorAddrs rawMpl) tp brkStart
          (mallocngFreeBudget false (16 * spans.length) b) ivs s0 sm sf
          hprocf hvt.2.2.1 hvt.2.1
        rw [hspm]
        simp only [sepConj_assoc]
        exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left he))

end CaseStudies.AlloyRlp.Proofs.Raw
