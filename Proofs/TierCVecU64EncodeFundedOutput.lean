module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeWriteReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFundedCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Funded real output malloc followed by canonical writing, stock temporary free and full return. -/
theorem tierCVecU64_encode_output_funded_return [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (out copy tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hreq : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ≤ tierCFundingMaxRequest n)
    (hcopy : copy ≠ 0#64) (halign : 16 ∣ copy.toNat)
    (hwrap : copy.toNat + 8 * values.length < 2^64)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values))
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = copy)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values))
    (hx23 : s0.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length))
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length)
    (hlr : s0.readReg64 .lr = nestedPl14.base + 240#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    let b' := mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size b)
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        wordEncodeSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗ mallocngIface.Block γ copy (8 * values.length))
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion s0.sp 144 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecU64Result (values.map BitVec.toNat))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec) ∗
            mallocngIface.Block γ data size ∗ MallocngPostEnv mallocngIface γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
  have hreqNat : (BitVec.ofNat 64 size).toNat = size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [size]; omega)]
  have hcall := tierCAllocator_malloc_funded_call
    (nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit s0 γ tp brkStart b ivs size hreq (by rw [hx0]; exact hreqNat)
    hpc hrun hsp hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 240#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨ivsm, hspm, hcsm, hprocm, _, _, _, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨⟨hdata, hdalign, hdwrap48, _⟩, hno⟩
  have hdwrap : (sm.readReg64 .x0).toNat + size < 2^64 := by omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfpm : sm.readReg64 .fp = sm.sp + 48#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := tierCVecU64_encode_write_return hAlloc γ entry sm values out (sm.readReg64 .x0)
    copy tp brkStart (mallocngAllocBudget true size b) ivsm hne hb hsize hdata hcopy halign hwrap
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm rfl
    (hcsm.1.trans hx19) (hcsm.2.1.trans hx20) (hcsm.2.2.1.trans hx21)
    (hcsm.2.2.2.1.trans hx22)
    (by unfold CalleeSavedPreserved at hcsm; simp_all)
    (by unfold CalleeSavedPreserved at hcsm; simp_all) hvm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ (by wp_close_oom_default)
  · rw [hspm]; sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccf, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      sm.readReg64 .x0, hdata, hdalign, hdwrap, Entails.trans hR ?_⟩
    rw [hspm]
    have henv := heapVecU8_postEnv_trans mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size b))
      ivs ivsm s0 sm sf hno
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left henv))))

end CaseStudies.AlloyRlp.Proofs
