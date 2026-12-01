module
public import CaseStudies.AlloyRlp.Proofs.NestedByteFundedGrowAll
public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual child-decoder MOV/BL and complete first/repeated funded byte growth.
The real RawVec is at the decoder's stack pointer; initialized tight16 bytes
and exact current environment/resource roots survive the call. -/
theorem nestedChild_grow_call_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8))
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (capacity, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcapacity : capacity ≤ n) (hlen : oldBs.length ≤ capacity)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 372#64) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (capacity, oldBs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedChildPl10.base + 372#64 ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (max (2 * capacity) 8, oldBs) ∧
          (Q ⊢ (s0.sp ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngTightInitBlock γ 16).interp data (max (2 * capacity) 8, oldBs) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedChildGrowBudget capacity oldBs b) roots sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes)) := by
  dsimp only
  have he := nestedChild_grow_call s0 hpc hrun
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl41.base) hcl
  refine SepWP.bind_sepPost he (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm heq
  subst sm
  let callState := ((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
    (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base
  apply SepWP.done hpcm hrunm
  intro hclc
  simp only [emp_sepConj]
  apply MultiPlacedLib.sepWP_of_other_block (s := callState) (j := 41) (by decide) hclc
  have hProc : MallocngProcPreserved s0 callState := by simp [callState, MallocngProcPreserved]
  have hg := nestedByte_grow_all_funded h n sInit γ callState s0.sp oldData tp brkStart capacity oldBs
    hWf b ivs hcapacity hlen hpcm hrunm hsp rfl hclc hfit hcost hcount hconserve hcover hmapped
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_
  · rw [← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 callState hProc rfl]
    dsimp only [callState, MallocngTightInitBlock]
    simp only [arm64_norm]
    sep_entail
  · rintro sf Q _ _ ⟨hspf, hcsf, hlrf, hprocf, hconf, hresf, roots, hcovf, hmapf, hno, data, hpure, hQ⟩
    refine ⟨hspf, ?_, hlrf, MallocngProcPreserved.trans hProc hprocf,
      hconf, hresf, roots, hcovf, hmapf, hno, data, hpure, hQ⟩
    simpa only [callState, CalleeSavedPreserved, arm64_norm] using hcsf

end CaseStudies.AlloyRlp.Proofs
