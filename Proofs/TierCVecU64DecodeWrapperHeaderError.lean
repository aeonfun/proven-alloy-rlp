module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderNoalloc
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperHeaderErrorReturn
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeWrapperEmpty
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendErrorBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every original malformed or non-list outer header executes the actual
wrapper and append BL through the zero-capacity error dispatch and both RETs.
No allocation occurs; every scratch byte and the unchanged heap return. -/
theorem tierCVecU64_decode_wrapper_header_error [RlpTierCHeapPlaced] (h : HeapContext)
    (s0 : State)
    (bytes : List UInt8) (e : DecodeError) (he : decodeBytesList bytes = .error e) (p out : BitVec 64)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let result : HeapResult := { error := e.code }
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out result
            0 h.budget ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  have hbudget : TierCHeapBudgetPost h bytes.length [] [] h.budget := by
    simpa [tierCU64AppendReleasedBudget, tierCU64AppendRunBudget] using
      tierCU64AppendReleasedBudget_reviewed_post h bytes.length [] (by simp)
  have hentry := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_enter s0 p out bytes.length hpc hrun hsp hx0 hx1 hx2)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 0) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp - 1360#64) 1248 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
    (SepWP.mono (heapVecU8_with_steps hentry) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_)
  · rw [memRegion_split_sub s0.sp 1360 1248 112]
    sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h19m, h20m, hstablem⟩, hQ⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    apply SepWP.done hpcm hrunm
    intro hclm
    have hc := SepWP.lift_noSyscalls
      (prog := nestedPC0.rebase nestedPl0.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_tierCVecU64_append_header_noalloc sm bytes e he p (s0.sp - 72#64) (s0.sp - 112#64)
        hb hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_arith) h0m h1m)
    rw [hlrm] at hc
    have hc' : SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) _ _ _ _ _ :=
      MultiPlacedLib.sepWP_of_other_block (j := 0) (by decide) hclm hc
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl12.base + 60#64) hclm
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := tierCU64WrapperSaved (s0.sp - 112#64) s0 ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        ((s0.sp - 96#64) ↦₆₄ 0#64) ∗ ((s0.sp - 88#64) ↦₆₄ 8#64) ∗
        ((s0.sp - 80#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp - 1360#64) 1136 ∗
        MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
      (heapVecU8_with_steps hc') ?_)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hspm, memRegion_split (s0.sp - 1360#64) 1136 112 (by decide)]
      sep_entail
    · intro sr R hpcr hrunr hr
      rcases hr with ⟨hcallsteps, hvmr, ⟨hspr, hcsr, hprocr⟩, hR⟩
      have h19r : sr.readReg64 .x19 = out := hcsr.1.trans h19m
      have h20r : sr.readReg64 .x20 = BitVec.ofNat 64 bytes.length := hcsr.2.1.trans h20m
      have hfpr : sr.readReg64 .fp = sr.sp + 64#64 := by
        have heq := hcsr.2.2.2.2.2.2.2.2.2.2.1
        rw [heq, hfpm, hspr, hspm]; bv_arith
      have hstabler : heapU64FinishStable s0 sr := by
        unfold CalleeSavedPreserved heapU64FinishStable at *
        unfold MallocngProcPreserved at *
        simp_all
      apply SepWP.done hpcr hrunr
      intro hclr
      apply SepWP.weaken_pre (sepConj_mono_left hR)
      simp only [sepExists_sepConj_left]
      apply SepWP.exists_elim
      intro index
      simp only [sepConj_assoc]
      apply SepWP.pure_elim
      intro hindex
      have herror : e.code ≠ 0 := by
        rw [← hindex.2]
        exact heapU8ErrorCode_nonzero index (by omega)
      have ht := SepWP.lift_noSyscalls
        (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        (pure_tierCVecU64_wrapper_header_error_return s0 sr out index (by omega) hpcr hrunr
          (by unfold State.spAligned at *; rw [hspr, hspm]; bv_arith) hfpr h19r hstabler)
      have ht' : SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) sr
          (memRegion sr.sp 16 ∗ ((sr.sp + 16#64) ↦₆₄ 0#64) ∗
            memRegion (sr.sp + 24#64) 16 ∗ ((sr.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index) ∗
            memRegion (sr.sp + 48#64) 16 ∗ tierCU64WrapperSaved sr.sp s0 ∗ memRegion out 40 ∗
            pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
          (sepPost (fun sf => ProofLib.NonSyscallPreserved sr sf ∧
            sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
            sf.sp = sr.sp + 112#64 ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved sr sf)
            (memRegion sr.sp 112 ∗ pointsToBytes out ((heapRecord 0 0
              { error := e.code }).map UInt8.toBitVec) ∗
              pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) := by
        rw [hindex.2] at ht
        exact SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
        (F := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗
          MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0))) ?_
      · rw [hspr, hspm, memRegion_split (s0.sp - 1360#64) 1136 112 (by decide)]
        rw [memRegion_split (s0.sp - 112#64 + 24#64) 8 8 (by decide)]
        rw [memRegion_split (s0.sp - 72#64 + 8#64) 8 8 (by decide)]
        sep_entail
      · intro sf S hpcf hrunf hf
        rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hS⟩
        have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
        refine ⟨h0f, by rw [hspr, hspm] at hspf; bv_arith, hcsf, hproc, Entails.trans hS ?_⟩
        have henv := heapVecU8_env_to_post h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          h.tp h.brkStart h.budget h.dynamicIvs s0 sf hproc
          (by rw [hvmf.2.2.1, hvmr.2.2.1, hvm.2.2.1])
          (hvmf.2.1.trans (hvmr.2.1.trans hvm.2.1))
        rw [hspr, hspm, memRegion_split_sub s0.sp 1360 1248 112]
        unfold tierCFreshOutput
        rw [if_pos herror]
        apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := ⌜TierCHeapBudgetPost h bytes.length [] [] h.budget⌝ ∗
            inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗
            memRegion (s0.sp - 112#64) 112 ∗ pointsToBytes out
              ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4) henv) ?_)
        all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
