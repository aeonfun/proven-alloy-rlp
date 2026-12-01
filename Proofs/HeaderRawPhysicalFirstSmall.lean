module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawFirstSmall
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalOutputRequest
public import CaseStudies.AlloyRlp.Proofs.HeaderRawTemporary

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Both actual mallocs, cache memcpy, conversion, temporary free and RET for
the small-count branch. The exact first/second allocator OOM remains an
internal, reachable-call obligation, never an assumed successful allocation. -/
theorem raw_first_malloc_small_finish_potential [RlpRawPlaced] 
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (input out tp brkStart : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : spans ≠ []) (hc : spans.length ≤ 32)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (16 * spans.length))
    (hx20 : s0.readReg64 .x20 = input)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 (16 * spans.length))
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx25 : s0.readReg64 .x25 = out)
    (hconsumed : s0.readReg64 .x24 - s0.readReg64 .x23 = BitVec.ofNat 64 consumed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hlr : s0.readReg64 .lr = rawPl16.base + 940#64)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
        memRegion out 56 ∗ memRegion s0.sp 16 ∗ memRegion (s0.sp + 528#64) 32 ∗
        rawSavedRegs (s0.sp + 560#64) entry)
      (rawAllocatedPost J γ entry s0 out tp brkStart spans consumed
        (mallocngFreeBudget false (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length)
            (mallocngAllocBudget true (16 * spans.length) b))) ivs)
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝) := by
  have hsize : 16 * spans.length < 2^64 := by omega
  have hto : (BitVec.ofNat 64 (16 * spans.length)).toNat = 16 * spans.length := by
    simp only [BitVec.toNat_ofNat]; omega
  have hreq : 16 * spans.length ≤ MallocngMaxAllocSize := by unfold MallocngMaxAllocSize; omega
  have hcall := raw_allocator_charged_call γ (BitVec.ofNat 64 (16 * spans.length))
    tp brkStart b ivs s0 (by simpa only [hto] using hreq) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  simp only [hto, hlr] at hcall
  have hcall' := SepWP.mono (heapVecU8_with_steps hcall) (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝)
    (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨⟨ho.1.1, by unfold rawDecoderPhysicalBound; have hc := ho.1.2; omega⟩, ho.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := rawPl16.base + 940#64) hcl
  refine heapVecU8_seq_frame hcall'
    (F := rawScanCachePost (s0.sp + 16#64) input 0 spans ∗
      memRegion out 56 ∗ memRegion s0.sp 16 ∗ memRegion (s0.sp + 528#64) 32 ∗
      rawSavedRegs (s0.sp + 560#64) entry) ?_
  intro sm Q hpcm hrunm ⟨hstepsm, hpotm, hchargem, hspm, hcsm, hprocm, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hdataBound, haccount⟩
  let temp := sm.readReg64 .x0
  have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 (16 * spans.length) := hcsm.2.2.1.trans hx21
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := hcsm.2.2.2.1.trans hx22
  have h20m : sm.readReg64 .x20 = input := hcsm.2.1.trans hx20
  have h25m : sm.readReg64 .x25 = out := hcsm.2.2.2.2.2.2.1.trans hx25
  have hvregs : calleeSavedVRegs sm = calleeSavedVRegs entry :=
    hcsm.2.2.2.2.2.2.2.2.2.2.2.trans hv
  have hconsm : sm.readReg64 .x24 - sm.readReg64 .x23 = BitVec.ofNat 64 consumed := by
    simp only [CalleeSavedPreserved] at hcsm; simp_all
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  wp_conv_pre => simp only [MallocngPostEnv, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  wp_focus_pure
  intro hnoFirst
  have htemp := raw_small_temporary sm input temp spans hc hdata rfl h21m h22m hpcm hrunm hspal hclm
  have htemp' := SepWP.mono
    (oom' := fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) b⌝)
    (heapVecU8_sepPost_with_steps htemp) (fun _ _ _ _ h => h) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := rawPl16.base + 984#64) hclm
  refine SepWP.bind_sepPost htemp'
    (F := (J).Block γ temp (16 * spans.length) ∗
      MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngAllocBudget true (16 * spans.length) b) ivsm sm ∗
      stackFrameAt s0.sp mallocngStackBytes ∗
      memRegion out 56 ∗ memRegion s0.sp 16 ∗ memRegion (s0.sp + 528#64) 32 ∗
      rawSavedRegs (s0.sp + 560#64) entry) (by rw [hspm]; sep_entail) ?_
  intro sn hpcn hrunn ⟨hstepsn, hnregs⟩
  apply SepWP.done hpcn hrunn
  intro hcln
  have hspn : sn.sp = s0.sp := hnregs.1.trans hspm
  have h0n : sn.readReg64 .x0 = input := by simp_all
  have h2n : sn.readReg64 .x2 = out := by simp_all
  have h19n : sn.readReg64 .x19 = temp := by simp_all
  have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 spans.length := by simp_all
  have h24n : sn.readReg64 .x24 = BitVec.ofNat 64 spans.length := by simp_all
  have hvn : calleeSavedVRegs sn = calleeSavedVRegs entry := by simp_all
  have hconsn : sn.readReg64 .x1 - sn.readReg64 .x23 = BitVec.ofNat 64 consumed := by simp_all
  have hprocTemp : MallocngProcPreserved sm sn := by
    simp only [MallocngProcPreserved] at hnregs ⊢; simp_all
  have hbrkn : sn.brk = sm.brk := by simp_all
  have hpermn : sn.mem.perm = sm.mem.perm := by simp_all
  have hspaln : sn.spAligned = true := by simpa only [State.spAligned, hspn] using hsp
  have hfinish := raw_output_request_finish_potential hAlloc γ entry sn input temp out tp brkStart
    spans consumed (mallocngAllocBudget true (16 * spans.length) b) ivsm hne hreq
    hdata halign hdataBound h0n h2n h19n h22n h24n hconsn hvn hpcn hrunn hspaln hcln
  refine SepWP.weaken_pre ?_ (SepWP.mono hfinish ?_ ?_)
  · rw [hspn, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart
      (mallocngAllocBudget true (16 * spans.length) b) ivsm sm sn hprocTemp hbrkn]
    rw [memRegion_split s0.sp 16 544 (by decide),
      memRegion_split (s0.sp + 16#64) 512 32 (by decide)]
    sep_entail
  · intro sf T _ _ hp
    have hproc : MallocngProcPreserved s0 sn := by unfold MallocngProcPreserved at *; simp_all
    have hno : MallocngNoOrphanMappings ivs ivsm s0.mem sn.mem := by
      simpa only [MallocngNoOrphanMappings, hpermn] using hnoFirst
    exact rawAllocatedPost_prefix J γ entry s0 sn sf out tp brkStart spans consumed _ ivs ivsm T hspn hproc hno hp
  · intro sf R hs ho
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨⟨Nat.le_trans hpotm (by simpa only [raw_potential_of_perm hpermn (by simp_all)] using ho.1.1), by
        have hc := ho.1.2
        have hp : sn.physMemAvail = sm.physMemAvail := (by simp_all : sn.physMemAvail = sm.physMemAvail)
        unfold rawDecoderPhysicalBound
        omega⟩, ho.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
