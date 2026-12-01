module

public import CaseStudies.AlloyRlp.Proofs.NestedVecCopiedCleanup
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthNumeric

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The whole actual wrapper continuation after nested_input returns:
arbitrary-child length pass, all child frees, outer free, exact enclosing list
length, complete 80-byte ABI frame and RET. Numeric bounds can be derived once
at export entry, before allocations; no post-allocation resource fit or
allocator-success premise is introduced. -/
theorem nestedVec_length_copied_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (data tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hpay : nestedListPayloadLength (children.map Prod.fst) < 2^64)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * children.length)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl18.base + 36#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hstable : nestedLengthHighStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let payload := nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) b)
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedLengthCopiedSaved s0.sp entry data children.length ∗ nestedInputCopied J γ data children ∗
        J.Block γ data (24 * children.length) ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 80 ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpass := SepWP.lift_noSyscalls
    (prog := nestedPC18.rebase nestedPl18.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_length_pass_numeric s0 children data hb hchildren hpc hrun hsp)
  simp only [hne, ↓reduceIte] at hpass
  have hpass' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x19 = data ∧
        sm.readReg64 .x20 = BitVec.ofNat 64 (nestedListPayloadLength (children.map Prod.fst)) ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 children.length ∧ nestedLengthPassStable s0 sm)
        ((((s0.sp + 16#64) ↦₆₄ data) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
          nestedLengthChildren data children)) :=
    SepWP.mono hpass (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl18.base + 168#64) hcl
  refine SepWP.bind_sepPost hpass'
    (F := memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      nestedLengthSavedTail s0.sp entry ∗ nestedInputCopyTokens J γ data children ∗
      J.Block γ data (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · rw [nestedInputCopied_length]
    unfold nestedLengthCopiedSaved
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h19m, h20m, h21m, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hentrym : nestedLengthHighStable entry sm := by
      unfold nestedLengthPassStable heapU64FinishStable nestedLengthHighStable MallocngProcPreserved at *
      simp_all
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2.2.2
    have henter := SepWP.lift_noSyscalls
      (prog := nestedPC18.rebase nestedPl18.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedVec_length_cleanup_enter sm data hpcm hrunm h19m)
    have henter' : SepWP _ _ _ _
        (sepPost (fun sn => ProofLib.NonSyscallPreserved sm sn ∧
          sn.readReg64 .x22 = data + 8#64 ∧ sn.sp = sm.sp ∧ sn.readReg64 .fp = sm.readReg64 .fp ∧
          sn.readReg64 .lr = sm.readReg64 .lr ∧ sn.readReg64 .x19 = data ∧
          sn.readReg64 .x20 = sm.readReg64 .x20 ∧ sn.readReg64 .x21 = sm.readReg64 .x21 ∧
          nestedLengthHighStable sm sn) emp) :=
      SepWP.mono henter (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl18.base + 188#64) hclm
    refine SepWP.bind_sepPost henter'
      (F := nestedLengthCopiedSaved s0.sp entry data children.length ∗ nestedInputCopied J γ data children ∗
        J.Block γ data (24 * children.length) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
    · rw [nestedInputCopied_length]
      unfold nestedLengthCopiedSaved
      sep_entail
    · intro sn hpcn hrunn hn
      rcases hn with ⟨hvn, h22n, hspn, _, _, h19n, h20n, h21n, hhighn⟩
      apply SepWP.done hpcn hrunn
      intro hcln
      have hspn0 : sn.sp = s0.sp := hspn.trans hstablem.1
      have hentryn : nestedLengthHighStable entry sn := by
        unfold nestedLengthHighStable MallocngProcPreserved at *
        simp_all
      have hprocn : MallocngProcPreserved s0 sn := by
        have hp := hhighn.2.2.2.2.2.2.2
        unfold MallocngProcPreserved at *
        simp_all
      have hvn0 := hvm.trans hvn
      have htail := nestedVec_length_copied_cleanup_return hAlloc γ entry sn children data tp brkStart
        (nestedListPayloadLength (children.map Prod.fst)) b ivs hne hb (fun child hc => (hchildren child hc).1)
        hpay hwf hdata hpcn hrunn (by simpa only [State.spAligned, hspn0] using hsp)
        h19n (h20n.trans h20m) (h21n.trans h21m) h22n hentryn hcln
      dsimp only at htail
      refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_
      · rw [hspn0, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sn hprocn hvn0.2.2.1]
        sep_entail
      · intro sf Q hpcf hrunf hf
        rcases hf with ⟨h0f, hspf, hcsf, hprocf, hQ⟩
        have hproc : MallocngProcPreserved s0 sf := by
          unfold MallocngProcPreserved at *
          simp_all
        refine ⟨h0f, by simpa only [hspn0] using hspf, hcsf, hproc, ?_⟩
        rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngFreeBudget false (24 * children.length) (nestedInputFreeBudget (children.map Prod.fst) b))
          ivs s0 sn sf hvn0.2.1, hspn0] at hQ
        exact hQ

end CaseStudies.AlloyRlp.Proofs
