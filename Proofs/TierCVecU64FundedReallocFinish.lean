module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorPrefix
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedReallocReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Entire original first-allocation finish_grow routine with funded malloc and exact successor resources. -/
theorem tierCVecU64_finish_realloc_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (8 * oldCapacity, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hreq : 8 * capacity ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n))
    (hpc : s0.pc = nestedPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        (MallocngTightInitBlock γ 16).interp oldData (8 * oldCapacity, oldBs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
          (8 * capacity, oldBs.take (8 * capacity)) ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (8 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (MallocngTightInitBlock γ 16).interp data (8 * capacity, oldBs.take (8 * capacity)) ∗
            MallocngEnv mallocngIface γ A tp brkStart (mallocngReallocBudget true (some (8 * oldCapacity, oldBs)) (8 * capacity) b) roots sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 30) hcl
  have hpref := tierCVecU64_finish_realloc_enter_preserved s0 out oldData oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC8.rebase nestedPl8.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = nestedPl8.base + 176#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        heapU64FinishStable s0 sm)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0))
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := (MallocngTightInitBlock γ 16).interp oldData (8 * oldCapacity, oldBs) ∗
      MallocngEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes) (by dsimp only [MallocngTightInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (8 * capacity)).toNat = 8 * capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block (j := 8) (by decide) hclm
  have hret := tierCVecU64_funded_realloc_finish_return h n sInit γ s0 sm out oldData
    (BitVec.ofNat 64 (8 * capacity)) tp brkStart (8 * oldCapacity) oldBs hWf b ivs
    (by simpa only [hbound] using hreq) hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm hf hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  refine SepWP.mono (SepWP.weaken_pre ?_ hret) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, hcon, hres,
      roots, hcov, hmap, hno, data, hpure, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, hcon, hres, roots, hcov, hmap,
      (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno), data, (by simpa only [hbound] using hpure), ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hspm, hbound] using hQ
  · intro sf R hs hm
    exact hm

end CaseStudies.AlloyRlp.Proofs
