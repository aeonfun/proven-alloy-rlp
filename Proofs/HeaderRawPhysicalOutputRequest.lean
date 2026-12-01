module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawOutputRequest
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalOutputAlloc
public import CaseStudies.AlloyRlp.Proofs.HeaderRawRequestsPure
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSnapshot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Common output-request entry through the real compiler marker, exact
malloc, conversion, temporary free and RET. No normal-return assumption is
made about malloc: its exact OOM has a reachable-call witness. -/
theorem raw_output_request_finish_potential [RlpRawPlaced] 
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (input temp out tp brkStart : BitVec 64)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : spans ≠ []) (hreq : 16 * spans.length ≤ MallocngMaxAllocSize)
    (htemp : temp ≠ 0#64) (ha : 16 ∣ temp.toNat)
    (hb : temp.toNat + 16 * spans.length < 2^64)
    (hx0 : s0.readReg64 .x0 = input) (hx2 : s0.readReg64 .x2 = out)
    (hx19 : s0.readReg64 .x19 = temp)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 spans.length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 spans.length)
    (hconsumed : s0.readReg64 .x1 - s0.readReg64 .x23 = BitVec.ofNat 64 consumed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hpc : s0.pc = rawPl16.base + 984#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        (J).Block γ temp (16 * spans.length) ∗ rawSliceDescriptors temp input spans ∗
        memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (rawAllocatedPost J γ entry s0 out tp brkStart spans consumed
        (mallocngFreeBudget false (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length) b)) ivs)
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound (16 * spans.length) b.peakCount⌝) := by
  have hsize : 16 * spans.length < 2^63 := by unfold MallocngMaxAllocSize at hreq; omega
  have hpos : 0 < spans.length := List.length_pos_iff.mpr hne
  have hpref := SepWP.lift_noSyscalls
    (prog := rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (raw_pure_output_request s0 spans.length hpos hsize hx22 hpc hrun hsp hcl)
  have hpref' : SepWP _ _ _ _ (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ _) emp) :=
    SepWP.mono hpref (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hprefOom := SepWP.mono (oom' := fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound (16 * spans.length) b.peakCount⌝)
    (heapVecU8_sepPost_with_steps hpref') (fun _ _ _ _ h => h) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := rawMpl.base 22) hcl
  refine SepWP.bind_sepPost hprefOom
    (F := (MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ∗
      (J).Block γ temp (16 * spans.length) ∗ rawSliceDescriptors temp input spans ∗
      memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
    (by sep_entail) ?_
  intro sm hpcm hrunm ⟨hsteps, hvm, hm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have h0m : sm.readReg64 .x0 = BitVec.ofNat 64 (16 * spans.length) := by simp_all
  have h19m : sm.readReg64 .x19 = temp := by unfold rawFirstRequestStable at hm; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 spans.length := by unfold rawFirstRequestStable at hm; simp_all
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 spans.length := by simp_all
  have h25m : sm.readReg64 .x25 = input := by simp_all
  have h27m : sm.readReg64 .x27 = out := by simp_all
  have hlrm : sm.readReg64 .lr = rawPl16.base + 1596#64 := by simp_all
  have hvregs : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold rawFirstRequestStable at hm; simp_all
  have hspm : sm.sp = s0.sp := hm.1.1
  have hprocm : MallocngProcPreserved s0 sm := by
    simp only [rawFirstRequestStable, MallocngProcPreserved] at hm ⊢
    simp_all
  have hconsm : sm.readReg64 .x26 - sm.readReg64 .x23 = BitVec.ofNat 64 consumed := by
    unfold rawFirstRequestStable at hm; simp_all
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hfinish := raw_output_malloc_finish_potential hAlloc γ entry sm input temp out tp brkStart spans consumed b ivs
    hne hreq htemp ha hb h0m h19m h22m h24m h25m h27m hconsm hvregs hpcm hrunm hlrm hspal hclm
  refine SepWP.weaken_pre ?_ (SepWP.mono (raw_wp_remember_pre hfinish) ?_ ?_)
  · rw [hspm, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q _ _ ⟨hret, hspf, hcsf, hprocf, data, hn, hal, hbd, hQ⟩
    refine ⟨hret, by rw [hspf, hspm], hcsf, ?_, data, hn, hal, hbd, ?_⟩
    · unfold MallocngProcPreserved at *; simp_all
    · simpa only [hspm, heapVecU8_postEnv_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngFreeBudget false (16 * spans.length) (mallocngAllocBudget true (16 * spans.length) b))
        ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs ho
    rw [sepConj_assoc, satisfies_pure_sepConj, satisfies_pure_sepConj] at ho
    rw [satisfies_pure_sepConj]
    rcases ho with ⟨⟨T, hT⟩, ho, hR⟩
    exact ⟨⟨by simpa only [raw_potential_of_pure hvm] using ho.1,
      by simpa only [hvm.2.2.2.2.1] using ho.2⟩, hR⟩

end CaseStudies.AlloyRlp.Proofs.Raw
