module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawOutputAlloc
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawFinish
public import CaseStudies.AlloyRlp.Proofs.HeaderRawDescriptorMemory

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- From the actual second malloc entry through conversion, temporary free,
record stores and RET. The only call premise is the allocator bundle. The
exact second-call OOM predicate is retained as an intermediate obligation. -/
theorem raw_output_malloc_finish_potential [RlpRawPlaced] 
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (input temp out tp brkStart : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : spans ≠ []) (hreq : 16 * spans.length ≤ MallocngMaxAllocSize)
    (htemp : temp ≠ 0#64) (ha : 16 ∣ temp.toNat)
    (hb : temp.toNat + 16 * spans.length < 2^64)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (16 * spans.length))
    (hx19 : s0.readReg64 .x19 = temp)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 spans.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hx27 : s0.readReg64 .x27 = out)
    (hconsumed : s0.readReg64 .x26 - s0.readReg64 .x23 = BitVec.ofNat 64 consumed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hlr : s0.readReg64 .lr = rawPl16.base + 1596#64)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        (J).Block γ temp (16 * spans.length) ∗ rawSliceDescriptors temp input spans ∗
        memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 656#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 16 * spans.length < 2^64 ∧
          (Q ⊢
            (pointsToBytes out ((rawRecord data.toNat spans.length
              {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
              memRegion s0.sp 656) ∗
            ((J).Block γ data (16 * spans.length) ∗ rawSpanDescriptors data spans) ∗
            MallocngPostEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart
              (mallocngFreeBudget false (16 * spans.length)
                (mallocngAllocBudget true (16 * spans.length) b)) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound (16 * spans.length) b.peakCount⌝) := by
  have hsize : 16 * spans.length < 2^64 := by
    unfold MallocngMaxAllocSize at hreq; omega
  have hto : (BitVec.ofNat 64 (16 * spans.length)).toNat = 16 * spans.length := by
    simp only [BitVec.toNat_ofNat]; omega
  have hcall := raw_allocator_charged_call γ (BitVec.ofNat 64 (16 * spans.length))
    tp brkStart b ivs s0 (by simpa only [hto] using hreq) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  simp only [hto, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := rawPl16.base + 1596#64) hcl
  refine heapVecU8_seq_frame hcall
    (F := (J).Block γ temp (16 * spans.length) ∗ rawSliceDescriptors temp input spans ∗
      memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry) ?_
  intro sm Q hpcm hrunm ⟨hpotm, hchargem, hspm, hcsm, hprocm, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hdataBound, haccount⟩
  let data := sm.readReg64 .x0
  have h19m : sm.readReg64 .x19 = temp := hcsm.1.trans hx19
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := hcsm.2.2.2.1.trans hx22
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 spans.length :=
    hcsm.2.2.2.2.2.1.trans hx24
  have h25m : sm.readReg64 .x25 = input := hcsm.2.2.2.2.2.2.1.trans hx25
  have h27m : sm.readReg64 .x27 = out := hcsm.2.2.2.2.2.2.2.2.1.trans hx27
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry :=
    hcsm.2.2.2.2.2.2.2.2.2.2.2.trans hv
  have hconsm : sm.readReg64 .x26 - sm.readReg64 .x23 = BitVec.ofNat 64 consumed := by
    simp only [CalleeSavedPreserved] at hcsm
    simp_all
  -- Open the post-call interval witness linearly; the original heap is
  -- consumed by the following real free, while its no-orphan fact is kept.
  wp_conv_pre => simp only [MallocngPostEnv, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  wp_focus_pure
  intro hnoFirst
  have hconv := SepWP.lift_noSyscalls
    (prog := rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (raw_output_convert sm input temp data spans hne hsize hdata rfl h19m h22m h24m h25m hpcm hrunm)
  have hconv' : SepWP _ _ _ _ (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧ _)
      (rawSliceDescriptors temp input spans ∗ rawSpanDescriptors data spans)) :=
    SepWP.mono hconv (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
    (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := rawMpl.base 21) hclm
  refine SepWP.bind_sepPost hconv'
    (F := (J).Block γ temp (16 * spans.length) ∗ (J).Block γ data (16 * spans.length) ∗
      MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngAllocBudget true (16 * spans.length) b) ivsm sm ∗
      stackFrameAt s0.sp mallocngStackBytes ∗
      memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
    (by sep_entail) ?_
  intro sn hpcn hrunn ⟨hvn, hnregs⟩
  apply SepWP.done hpcn hrunn
  intro hcln
  have hspn : sn.sp = s0.sp := hnregs.1.trans hspm
  have h0n : sn.readReg64 .x0 = temp := hnregs.2.1
  have h19n : sn.readReg64 .x19 = out := by simp_all
  have h20n : sn.readReg64 .x20 = data := by simp_all
  have h21n : sn.readReg64 .x21 = BitVec.ofNat 64 consumed := by simp_all
  have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 spans.length := by simp_all
  have hvn' : calleeSavedVRegs sn = calleeSavedVRegs entry := by simp_all
  have hlrn : sn.readReg64 .lr = rawPl16.base + 1672#64 := by simp_all
  have hspal : sn.spAligned = true := by simpa only [State.spAligned, hspn] using hsp
  have hfree := raw_free_finish hAlloc γ entry sn temp out data tp brkStart spans consumed
    (mallocngAllocBudget true (16 * spans.length) b) ivsm htemp ha hb h0n h19n h20n h21n
    h22n hvn' hpcn hrunn hlrn hspal hcln
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hfree
    (F := (J).Block γ data (16 * spans.length) ∗ rawSpanDescriptors data spans) ?_)
  · rw [hspn, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart
      (mallocngAllocBudget true (16 * spans.length) b) ivsm sm sn
      hnregs.2.2.2.2.2.2.2.2.2.2.2 hvn.2.2.1]
    have hforget : rawSliceDescriptors temp input spans ⊢ memRegion temp (16 * spans.length) := by
      rw [rawSliceDescriptors_bytes]
      simpa only [List.length_map, rawSliceDescriptorBytes_length] using
        pointsToBytes_entails_memRegion temp ((rawSliceDescriptorBytes input spans).map UInt8.toBitVec)
    simp only [sepConj_assoc]
    refine Entails.trans (sepConj_mono_left hforget) ?_
    sep_entail
  · intro sf T hpcf hrunf ⟨hret, hspf, hcsf, hprocf, hT⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hret, by rw [hspf, hspn], hcsf, ?_, data, hdata, halign, hdataBound, ?_⟩
    · unfold MallocngProcPreserved at *; simp_all
    · have hno : MallocngNoOrphanMappings ivs ivsm s0.mem sn.mem := by
        simpa only [MallocngNoOrphanMappings, hvn.2.1] using (by assumption : MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem)
      have he := heapVecU8_postEnv_trans J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngFreeBudget false (16 * spans.length) (mallocngAllocBudget true (16 * spans.length) b))
        ivs ivsm s0 sn sf hno
      -- The framed output token and initialized spans remain transferable.
      refine Entails.trans (sepConj_mono_left hT) ?_
      rw [hspn]
      simp only [sepConj_assoc]
      refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left he))) ?_
      sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
