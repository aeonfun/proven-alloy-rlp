module

public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeOutput
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact typed dangling-eight empty ownership and unchanged budget. -/
theorem tierCVecU64_empty_output (h : HeapContext) (n : Nat) (out : BitVec 64) :
    pointsToBytes out ((heapRecord 8 0 { consumed := 1 }).map UInt8.toBitVec) ⊢
      tierCFreshOutput h n 8 8 out { consumed := 1 } 0 h.budget := by
  have hb : TierCHeapBudgetPost h n [] [0] h.budget := by
    simpa [tierCU64AppendRunBudget, tierCVecCapacity] using
      tierCU64AppendRunBudget_reviewed_post h n [] (by simp)
  have hp : (0 : Nat) = 8 * 0 ∧ 0 ≤ (0 : Nat) ∧ (8#64) ≠ 0#64 ∧
      (8#64).toNat % 8 = 0 ∧ 8 * 0 < 2^63 ∧ (8#64).toNat + 8 * 0 ≤ 2^64 := by decide
  have hf : TierCFreshVecShape (8#64) 8 0 0 ∧ (0 : Nat) = 0 ∧
      TierCHeapBudgetPost h n [] [8 * 0] h.budget := ⟨by decide, rfl, hb⟩
  simp only [tierCFreshOutput, HeapResult.error, ne_eq, not_true_eq_false, ↓reduceIte]
  apply Entails.sepExists_right (8#64)
  apply Entails.sepExists_right (0 : Nat)
  apply Entails.trans (Entails.pure_right hp (Entails.refl _))
  apply Entails.trans (Entails.pure_right hf (Entails.refl _))
  simp only [tierCOwnedVec, tierCVecStorage, ↓reduceIte, sepConj_emp]
  sep_entail

/-- The actual canonical empty-list wrapper and relocated append call through
both complete ABI returns. No allocator call occurs and the typed dangling
pointer is eight, exactly as required by the reviewed fresh-vector contract. -/
theorem tierCVecU64_decode_wrapper_empty [RlpTierCHeapPlaced] (h : HeapContext)
    (s0 : State)
    (suffix : List UInt8) (p out : BitVec 64)
    (hb : (192 :: suffix).length < 2^64)    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (192 :: suffix).length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let bytes := 192 :: suffix
    let result : HeapResult := { consumed := 1 }
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out result
            0 h.budget ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  let bytes : List UInt8 := 192 :: suffix
  have hbudget := tierCU64AppendRunBudget_reviewed_post h bytes.length [] (by simp)
  have he := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_enter s0 p out bytes.length hpc hrun hsp hx0 hx1 hx2)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 0) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp - 1360#64) 1248 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
    (SepWP.mono (heapVecU8_with_steps he) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_)
  · rw [memRegion_split_sub s0.sp 1360 1248 112]
    sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h19m, h20m, hstablem⟩, hQ⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    apply SepWP.done hpcm hrunm
    intro hclm
    have hc := tierCVecU64_append_empty sm suffix (s0.sp - 112#64) p (s0.sp - 72#64)
      hb hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_arith) h0m h1m
    rw [hlrm] at hc
    have hc' : SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) _ _ _ _ _ :=
      MultiPlacedLib.sepWP_of_other_block (j := 0) (by decide) hclm hc
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl12.base + 60#64) hclm
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := tierCU64WrapperSaved (s0.sp - 112#64) s0 ∗ memRegion out 40 ∗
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
      have h20r : sr.readReg64 .x20 = BitVec.ofNat 64 (192 :: suffix).length := hcsr.2.1.trans h20m
      have hfpr : sr.readReg64 .fp = sr.sp + 64#64 := by
        have heq := hcsr.2.2.2.2.2.2.2.2.2.2.1
        rw [heq, hfpm, hspr, hspm]; bv_arith
      have hstabler : heapU64FinishStable s0 sr := by
        unfold CalleeSavedPreserved heapU64FinishStable at *
        unfold MallocngProcPreserved at *
        simp_all
      apply SepWP.done hpcr hrunr
      intro hclr
      have ht := SepWP.lift_noSyscalls
        (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        (pure_tierCVecU64_wrapper_return s0 sr (p + 1#64) out 8#64
          0 0 bytes.length suffix.length [] (by decide) (by simp [bytes]) hpcr hrunr
          (by unfold State.spAligned at *; rw [hspr, hspm]; bv_arith) h19r h20r hfpr hstabler)
      have ht' : SepWP _ _ _ _
          (sepPost (fun sf => ProofLib.NonSyscallPreserved sr sf ∧ sf.readReg64 .x0 = 0#64 ∧
            sf.sp = sr.sp + 112#64 ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved sr sf)
            (memRegion sr.sp 112 ∗ pointsToBytes out ((heapRecord 8 0
              ⟨[], 0, bytes.length - suffix.length, 0⟩).map UInt8.toBitVec))) :=
        SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
        (F := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗
          MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0))) ?_
      · apply Entails.trans (sepConj_mono_left hR)
        rw [hspr, hspm, memRegion_split (s0.sp - 1360#64) 1136 112 (by decide)]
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
        have hconsumed : bytes.length - suffix.length = 1 := by simp [bytes]
        rw [hconsumed, hspr, hspm, memRegion_split_sub s0.sp 1360 1248 112]
        have houtput := tierCVecU64_empty_output h bytes.length out
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗ memRegion (s0.sp - 112#64) 112)
          (sepConj_mono houtput henv)) ?_)
        all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
