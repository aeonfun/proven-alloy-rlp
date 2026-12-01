module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All instructions after outer malloc succeeds: actual cursor setup, any
number of child allocations/copies, final RawVec stores, all 96 saved bytes,
ABI restoration and RET. This is an internal continuation, retaining the real
reachable-stock-entry OOM witness for an unsuccessful later child allocation. -/
theorem nestedInput_copy_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed data tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ MallocngMaxAllocSize)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl9.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 children.length)
    (hx20 : s0.readReg64 .x20 = out) (hx23 : s0.readReg64 .x23 = borrowed)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedInputBorrowed borrowed children ∗ memRegion data (24 * children.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗ J.Block γ data (24 * children.length))
      (fun sf Q => sf.sp = s0.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ copies : List (List UInt8 × BitVec 64), copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion s0.sp 96 ∗
            J.Block γ data (24 * children.length) ∗
            MallocngPostEnv J γ A tp brkStart (nestedInputBudget (children.map Prod.fst) b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜NestedInputLoopOom (children.map Prod.fst) b s0 sf⌝) := by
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
      (fun sf => ⌜NestedInputLoopOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 136#64) hcl
  refine SepWP.bind_sepPost hpref'
    (F := nestedInputBorrowed borrowed children ∗ memRegion data (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗
      J.Block γ data (24 * children.length)) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h21m, h22m, h26m, h27m, h28m, hspm, hfpm, h19m, h20m, hvmregs, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hloop := nestedInput_loop hAlloc γ sm children borrowed data tp brkStart b ivs hne hb hchildren
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h26m h27m h28m hclm
  dsimp only at hloop
  have hloop' : SepWP _ _ _ _ _ (fun sf => ⌜NestedInputLoopOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono hloop (fun _ _ _ _ hf => hf) (by
      intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨nestedInputLoopOom_prefix hsteps ho.1, ho.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 232#64) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := nestedInputSaved s0.sp entry ∗ memRegion out 24 ∗
    J.Block γ data (24 * children.length)) hloop' ?_)
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hspm]
    sep_entail
  · intro sn Q hpcn hrunn hn
    rcases hn with ⟨_, _, _, hstablen, copies, hcopies, hQ⟩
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
        (fun sf => ⌜NestedInputLoopOom (children.map Prod.fst) b s0 sf⌝) :=
      SepWP.mono hret (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) (by wp_close_oom_default)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hret'
      (F := nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ data copies ∗
        J.Block γ data (24 * children.length) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedInputBudget (children.map Prod.fst) b) ivs s0 sn ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (nestedInputBudget (children.map Prod.fst) b) ivs s0 sm sn hvm.2.1, hspm, hspn]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨⟨hvf, hspf, hcsf, hprocf⟩, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨by simpa only [hspn] using hspf, hcsf, hproc, copies, hcopies, Entails.trans hR ?_⟩
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (nestedInputBudget (children.map Prod.fst) b) ivs s0 sn sf
        hprocf hvf.2.2.1 hvf.2.1
      apply Entails.trans (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))))
      rw [hspn]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
