module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawListAllocate
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalFirstSmall
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalFirstLarge
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Every positive first-pass count follows the real capacity/cache branch,
both actual allocations, the copy or complete rescan, conversion, free and
success RET. The exact malloc OOM witness remains to be excluded from the
reviewed resource precondition in the final export. -/
theorem raw_list_allocate_potential [RlpRawPlaced] 
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (input out tp brkStart : BitVec 64) (bytes : List UInt8) (off len : Nat)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : spans ≠ []) (hreq : 16 * spans.length ≤ MallocngMaxAllocSize)
    (hs : rawItemSpans len off ((bytes.drop off).take len) = .ok spans)
    (hbound : off + len ≤ bytes.length) (hlen : 0 < len) (hbytes : bytes.length < 2^64)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hx19 : s0.readReg64 .x19 = input + BitVec.ofNat 64 off)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 len)
    (hfp : s0.readReg64 .x29 = s0.sp + 560#64)
    (hconsumed : BitVec.ofNat 64 bytes.length - s0.readReg64 .x23 = BitVec.ofNat 64 consumed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hpc : s0.pc = rawPl16.base + 900#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input bytes ∗ rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
        memRegion out 56 ∗ memRegion s0.sp 16 ∗ memRegion (s0.sp + 528#64) 32 ∗
        rawSavedRegs (s0.sp + 560#64) entry)
      (rawFramedAllocatedPost J γ entry s0 out tp brkStart spans consumed
        (mallocngFreeBudget false (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length)
            (mallocngAllocBudget true (16 * spans.length) b))) ivs (inputBytes input bytes))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝) := by
  have hsize : 16 * spans.length < 2^63 := by unfold MallocngMaxAllocSize at hreq; omega
  have hpos : 0 < spans.length := List.length_pos_iff.mpr hne
  by_cases hc : spans.length ≤ 32
  · have hpref := SepWP.lift_noSyscalls
      (prog := rawPC16.rebase rawPl16.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (raw_pure_first_request_small s0 spans.length ⟨hpos, hc⟩ hx22 hpc hrun hsp hcl)
    have hprefSpatial : SepWP _ _ _ _ (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ _) emp) :=
      SepWP.mono hpref (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    have hpref' := SepWP.mono
      (oom' := fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝)
      (heapVecU8_sepPost_with_steps hprefSpatial) (fun _ _ _ _ h => h) (by wp_close_oom_default)
    apply MultiPlacedLib.seq_codeLoaded (mid := rawMpl.base 22) hcl
    refine SepWP.bind_sepPost hpref'
      (F := (MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input bytes ∗ rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
        memRegion out 56 ∗ memRegion s0.sp 16 ∗ memRegion (s0.sp + 528#64) 32 ∗
        rawSavedRegs (s0.sp + 560#64) entry) (by sep_entail) ?_
    intro sm hpcm hrunm ⟨hsteps, hvm, hm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm : sm.sp = s0.sp := hm.1.1
    have h0m : sm.readReg64 .x0 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
    have h20m : sm.readReg64 .x20 = input := by simp_all
    have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
    have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := by unfold rawFirstRequestStable at hm; simp_all
    have h25m : sm.readReg64 .x25 = out := by simp_all
    have hconsm : sm.readReg64 .x24 - sm.readReg64 .x23 = BitVec.ofNat 64 consumed := by
      unfold rawFirstRequestStable at hm; simp_all
    have hvr : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold rawFirstRequestStable at hm; simp_all
    have hlrm : sm.readReg64 .lr = rawPl16.base + 940#64 := by simp_all
    have hprocm : MallocngProcPreserved s0 sm := by
      simp only [rawFirstRequestStable, MallocngProcPreserved] at hm ⊢; simp_all
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have hfinish := raw_first_malloc_small_finish_potential hAlloc γ entry sm input out tp brkStart spans consumed
      b ivs hne hc h0m h20m h21m h22m h25m hconsm hvr hpcm hrunm hlrm hspal hclm
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (SepWP.mono hfinish (fun _ _ _ _ hp => hp) ?_) (F := inputBytes input bytes) ?_)
    · rw [hspm, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      sep_entail
    · intro sf R hst ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨⟨by simpa only [raw_potential_of_pure hvm] using ho.1.1,
        by simpa only [hvm.2.2.2.2.1] using ho.1.2⟩, ho.2⟩
    · intro sf T hpcf hrunf hp
      apply SepWP.done hpcf hrunf
      exact ⟨T, rawAllocatedPost_prefix J γ entry s0 sm sf out tp brkStart spans consumed _ ivs ivs T
        hspm hprocm (heap_noOrphan_of_perm ivs hvm.2.1) hp, Entails.refl _⟩
  · have hpref := SepWP.lift_noSyscalls
      (prog := rawPC16.rebase rawPl16.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (raw_pure_first_request_large s0 spans.length (by omega) hsize hx22 hpc hrun hsp hcl)
    have hprefSpatial : SepWP _ _ _ _ (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ _)
        ((s0.sp + 8#64) ↦₆₄ s0.readReg64 .x2)) :=
      SepWP.mono hpref (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    have hpref' := SepWP.mono
      (oom' := fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝)
      (heapVecU8_sepPost_with_steps hprefSpatial) (fun _ _ _ _ h => h) (by wp_close_oom_default)
    apply MultiPlacedLib.seq_codeLoaded (mid := rawMpl.base 22) hcl
    refine SepWP.bind_sepPost hpref'
      (F := (MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input bytes ∗ rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
        memRegion out 56 ∗ memRegion s0.sp 8 ∗ memRegion (s0.sp + 528#64) 32 ∗
        rawSavedRegs (s0.sp + 560#64) entry) ?_ ?_
    · rw [memRegion_split s0.sp 8 8 (by decide)]
      sep_entail
    · intro sm hpcm hrunm ⟨hsteps, hvm, hm⟩
      apply SepWP.done hpcm hrunm
      intro hclm
      have hspm : sm.sp = s0.sp := hm.1.1
      have h0m : sm.readReg64 .x0 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
      have h19m : sm.readReg64 .x19 = input + BitVec.ofNat 64 off := by unfold rawFirstRequestStable at hm; simp_all
      have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
      have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := by unfold rawFirstRequestStable at hm; simp_all
      have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 len := by simp_all
      have h26m : sm.readReg64 .x26 = BitVec.ofNat 64 bytes.length := by simp_all
      have h27m : sm.readReg64 .x27 = input := by simp_all
      have hfpm : sm.readReg64 .x29 = sm.sp + 560#64 := by unfold rawFirstRequestStable at hm; simp_all
      have hconsm : BitVec.ofNat 64 bytes.length - sm.readReg64 .x23 = BitVec.ofNat 64 consumed := by
        unfold rawFirstRequestStable at hm; simp_all
      have hvr : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold rawFirstRequestStable at hm; simp_all
      have hlrm : sm.readReg64 .lr = rawPl16.base + 1208#64 := by simp_all
      have hprocm : MallocngProcPreserved s0 sm := by
        simp only [rawFirstRequestStable, MallocngProcPreserved] at hm ⊢; simp_all
      have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
      have hfinish := raw_first_malloc_large_finish_potential hAlloc γ entry sm input out tp brkStart bytes off len spans consumed
        b ivs hne hreq hs hbound hlen hbytes h0m h19m h21m h22m h24m h26m h27m hfpm hconsm hvr
        hpcm hrunm hlrm hspal hclm
      refine SepWP.weaken_pre ?_ (SepWP.mono hfinish ?_ ?_)
      · rw [hspm, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
        have hcache : rawScanCachePost (s0.sp + 16#64) input 0 spans ⊢ memRegion (s0.sp + 16#64) 512 := by
          simpa [rawScanCacheTail] using rawScanCachePost_forget (s0.sp + 16#64) input 0 spans
        refine Entails.trans (by sep_entail) (Entails.trans (sepConj_mono_left (Q :=
          ((s0.sp + 8#64) ↦₆₄ out) ∗
          MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
          stackFrameAt s0.sp mallocngStackBytes ∗ inputBytes input bytes ∗ memRegion out 56 ∗
          memRegion s0.sp 8 ∗ memRegion (s0.sp + 528#64) 32 ∗ rawSavedRegs (s0.sp + 560#64) entry)
          hcache) ?_)
        rw [memRegion_split (s0.sp + 528#64) 24 8 (by decide)]
        sep_entail
      · intro sf Q _ _ ⟨T, hp, hQ⟩
        exact ⟨T, rawAllocatedPost_prefix J γ entry s0 sm sf out tp brkStart spans consumed _ ivs ivs T
          hspm hprocm (heap_noOrphan_of_perm ivs hvm.2.1) hp, hQ⟩
      · intro sf R hst ho
        rw [satisfies_pure_sepConj] at ho ⊢
        exact ⟨⟨by simpa only [raw_potential_of_pure hvm] using ho.1.1,
        by simpa only [hvm.2.2.2.2.1] using ho.1.2⟩, ho.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
