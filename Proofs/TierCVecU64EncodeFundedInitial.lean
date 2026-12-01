module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedCopy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original encoder entry, funded copy malloc, memcpy and sizing preserve exact resources. -/
theorem tierCVecU64_encode_initial_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (values : List (BitVec 64)) (input out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^63)
    (hreq : 8 * values.length ≤ tierCFundingMaxRequest n)
    (hencoded : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = input)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 values.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 144#64) 144 ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
        inputBytes input (u64Slice values) ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 size ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 size ∧ sf.readReg64 .lr = nestedPl14.base + 240#64 ∧
        sf.sp = s0.sp - 144#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, sf.readReg64 .x20 = data ∧
          sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * values.length < 2^64 ∧
          (Q ⊢ mallocngIface.Block γ data (8 * values.length) ∗
            pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗ inputBytes input (u64Slice values) ∗
            wordEncodeSaved (s0.sp - 144#64) s0 ∗ memRegion out 40 ∗
            MallocngEnv mallocngIface γ A tp brkStart (mallocngAllocBudget true (8 * values.length) b) roots sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_enter s0 input out values.length (List.length_pos_iff.mpr hne)
      hb hpc hrun hsp hx0 hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 144#64 ∧ sm.readReg64 .fp = s0.sp - 96#64 ∧
        sm.readReg64 .lr = nestedPl14.base + 88#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x19 = out ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x23 = input ∧
        wordEncodeHighStable s0 sm) (wordEncodeSaved (s0.sp - 144#64) s0))
      (fun _ => ⌜False⌝) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
      inputBytes input (u64Slice values) ∗ memRegion out 40) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, hfpm, hlrm, h0m, h19m, h21m, h22m, h23m, hhighm⟩
  have hprocm : MallocngProcPreserved s0 sm := hhighm.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := tierCVecU64_encode_copy_funded h n sInit γ s0 sm values input out tp brkStart b ivs
    hne (by omega) hreq hencoded hpcm hrunm (by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith)
    h0m h19m h21m h22m h23m hlrm hhighm hclm hf hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, h22f, hlrf, hspf, hfpf, h19f, h21f, h24f, hhighf,
      hcon, hres, roots, hcov, hmap, hno, data, h20f, h23f, hdata, halign, hwrap, hQ⟩
    refine ⟨h0f, h22f, hlrf, hspf.trans hspm, hfpf.trans hfpm, h19f, h21f, h24f, hhighf,
      hcon, hres, roots, hcov, hmap,
      (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno),
      data, h20f, h23f, hdata, halign, hwrap, ?_⟩
    simpa only [hspm] using hQ
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
