module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete funded child-copy loop, result stores, frame restoration and RET after outer malloc. -/
theorem nestedInput_funded_copy_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed data tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ tierCFundingMaxRequest n)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl9.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 children.length)
    (hx20 : s0.readReg64 .x20 = out) (hx23 : s0.readReg64 .x23 = borrowed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : (nestedInputBudget (children.map Prod.fst) b).peakCost ≤ tierCFundingPeakCost h n)
    (hcount : (nestedInputBudget (children.map Prod.fst) b).peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedInputBorrowed borrowed children ∗ memRegion data (24 * children.length) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗ mallocngIface.Block γ data (24 * children.length))
      (fun sf Q => sf.sp = s0.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ copies : List (List UInt8 × BitVec 64), copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion s0.sp 96 ∗
            mallocngIface.Block γ data (24 * children.length) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedInputBudget (children.map Prod.fst) b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hpos := List.length_pos_iff.mpr hne
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_outer_resume s0 data borrowed children.length hpos (by omega) hdata
      hpc hrun hx0 hx19 hx23)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x21 = data ∧ sm.readReg64 .x22 = BitVec.ofNat 64 children.length ∧
        sm.readReg64 .x26 = BitVec.ofNat 64 children.length ∧
        sm.readReg64 .x27 = data + 16#64 ∧ sm.readReg64 .x28 = borrowed + 8#64 ∧
        sm.sp = s0.sp ∧ sm.readReg64 .fp = s0.readReg64 .fp ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 children.length ∧ sm.readReg64 .x20 = s0.readReg64 .x20 ∧
        calleeSavedVRegs sm = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sm) emp)
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 136#64) hcl
  refine SepWP.bind_sepPost hpref'
    (F := nestedInputBorrowed borrowed children ∗ memRegion data (24 * children.length) ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗
      mallocngIface.Block γ data (24 * children.length)) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h21m, h22m, h26m, h27m, h28m, hspm, hfpm, h19m, h20m, hvmregs, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hloop := nestedInput_funded_loop h n sInit γ sm children borrowed data tp brkStart b ivs hne hb hchildren
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h26m h27m h28m hclm hf hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at hloop
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 232#64) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗
    mallocngIface.Block γ data (24 * children.length)) hloop ?_)
  · rw [← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hspm]
    sep_entail
  · intro sn Q hpcn hrunn hn
    rcases hn with ⟨_, _, _, hstablen, hconn, roots, hcovn, hmapn, hnon, copies, hcopies, hQ⟩
    apply SepWP.done hpcn hrunn
    intro hcln
    have h19n : sn.readReg64 .x19 = BitVec.ofNat 64 children.length := hstablen.2.2.1.trans h19m
    have h20n : sn.readReg64 .x20 = out := hstablen.2.2.2.1.trans (h20m.trans hx20)
    have h21n : sn.readReg64 .x21 = data := hstablen.2.2.2.2.1.trans h21m
    have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 children.length := hstablen.2.2.2.2.2.1.trans h22m
    have hspn : sn.sp = s0.sp := hstablen.1.trans hspm
    have hvn : calleeSavedVRegs sn = calleeSavedVRegs entry :=
      hstablen.2.2.2.2.2.2.1.trans (hvmregs.trans hv)
    have hprocn : MallocngProcPreserved s0 sn := by
      have hp := hstablen.2.2.2.2.2.2.2
      unfold MallocngProcPreserved at *
      simp_all
    have hret := SepWP.lift_noSyscalls
      (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedInput_return entry sn out data children.length children.length hpcn hrunn
        (by simpa only [State.spAligned, hspn] using hsp) h19n h20n h21n h22n hvn)
    have hret' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧
          sf.sp = sn.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sn sf)
          (memRegion sn.sp 96 ∗ (out ↦₆₄ BitVec.ofNat 64 children.length) ∗
            ((out + 8#64) ↦₆₄ data) ∗ ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length)))
        (fun _ => ⌜False⌝) :=
      SepWP.mono hret (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hret'
      (F := nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ data copies ∗
        mallocngIface.Block γ data (24 * children.length) ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedInputBudget (children.map Prod.fst) b) roots sn ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hspm, hspn]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨⟨hvf, hspf, hcsf, hprocf⟩, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨by simpa only [hspn] using hspf, hcsf, hproc,
        (by unfold physPlusRw; rw [hvf.2.2.2.2.1, rwBytes_congr (congrFun hvf.2.1)]; exact hconn),
        roots, heapRwCover_of_perm _ _ _ roots hcovn (congrFun hvf.2.1),
        (by simpa only [hvf.2.1] using hmapn),
        (by simpa only [MallocngNoOrphanMappings, hvf.2.1, hvm.2.1] using hnon),
        copies, hcopies, Entails.trans hR ?_⟩
      rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (nestedInputBudget (children.map Prod.fst) b) roots sn sf hprocf hvf.2.2.1]
      rw [hspn]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
