module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedGrowAll
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original decoder save/argument/BL sequence, complete first or repeated
funded grow_one, and return to its real continuation, with exact initialized
tight16 ownership and the same current heap/resource roots. -/
theorem tierCVecU64_append_grow_call_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8))
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (8 * capacity, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcapacity : capacity ≤ n) (hlen : oldBs.length ≤ 8 * capacity)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 516#64) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, oldBs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr (nestedPl0.base + 516#64)).setPC nestedPl7.base) sf ∧
        sf.readReg64 .lr = nestedPl0.base + 516#64 ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
          (8 * max (2 * capacity) 4, oldBs) ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data
              (8 * max (2 * capacity) 4, oldBs) ∗
            MallocngEnv mallocngIface γ A tp brkStart (tierCU64GrowBudget capacity oldBs b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hEnter := tierCVecU64_append_grow_call s0 vec hx2 hpc hrun
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl7.base) hcl
  refine SepWP.bind_sepPost hEnter (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm heq
  subst sm
  let callState := ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr
    (nestedPl0.base + 516#64)).setPC nestedPl7.base)
  apply SepWP.done hpcm hrunm
  intro hclc
  simp only [emp_sepConj]
  apply MultiPlacedLib.sepWP_of_other_block (s := callState) (j := 7) (by decide) hclc
  have hProc : MallocngProcPreserved s0 callState := by simp [callState, MallocngProcPreserved]
  have hRun := tierCVecU64_grow_all_funded h n sInit γ callState vec oldData tp brkStart capacity oldBs
    hWf b ivs hcapacity hlen hpcm hrunm hsp rfl hclc hfit hcost hcount hconserve hcover hmapped
  refine SepWP.mono (SepWP.weaken_pre ?_ hRun) ?_
  · rw [← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 callState hProc rfl]
    dsimp only [callState, MallocngTightInitBlock]
    simp only [arm64_norm]
    sep_entail
  · rintro sf Q _ _ ⟨hspf, hcsf, hlrf, hprocf, hconf, hresf, roots, hcovf, hmapf, hno, data, hpure, hQ⟩
    exact ⟨hspf, hcsf, hlrf, MallocngProcPreserved.trans hProc hprocf,
      hconf, hresf, roots, hcovf, hmapf, hno, data, hpure, hQ⟩

end CaseStudies.AlloyRlp.Proofs
