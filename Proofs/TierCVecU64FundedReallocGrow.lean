module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedReallocFinish
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete repeated word-vector growth, executing funded stock realloc and restoring both real frames with exact resources. -/
theorem tierCVecU64_grow_realloc_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (8 * capacity, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^59)
    (hreq : 8 * max (2 * capacity) 4 ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n))
    (hpc : s0.pc = nestedPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC7.rebase nestedPl7.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, oldBs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
          (8 * max (2 * capacity) 4, oldBs.take (8 * max (2 * capacity) 4)) ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data
              (8 * max (2 * capacity) 4, oldBs.take (8 * max (2 * capacity) 4)) ∗
            MallocngEnv mallocngIface γ A tp brkStart (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl8.base) hcl
  have hp := tierCVecU64_grow_enter_preserved s0 vec oldData capacity (by omega) hpc hrun hsp hx0
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC7.rebase nestedPl7.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 64#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = nestedPl7.base + 60#64 ∧ sm.readReg64 .x0 = s0.sp - 56#64 ∧
        sm.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x2 = oldData ∧
        sm.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧ sm.readReg64 .x4 = 8#64 ∧ sm.readReg64 .x5 = 8#64 ∧
        sm.readReg64 .x19 = vec ∧
        sm.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧ heapU8GrowStable s0 sm)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (s0.sp - 64#64) 32 ∗ heapU8GrowSaved (s0.sp - 64#64) s0))
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 112#64) 48 ∗
      (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, oldBs) ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by dsimp only [MallocngTightInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h4m, h5m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hframe : sm.sp - 48#64 = s0.sp - 112#64 := by rw [hspm]; bv_arith
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide)]
    congr 2
    bv_arith
  apply MultiPlacedLib.sepWP_of_other_block (j := 8) (by decide) hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl7.base + 60#64) hclm
  have hf := tierCVecU64_finish_realloc_funded h n sInit γ sm (s0.sp - 56#64) oldData tp brkStart
    capacity (max (2 * capacity) 4) oldBs hWf b ivs hpos (by omega) (by omega) (by omega) hreq
    hpcm hrunm hspal h0m h1m h2m h3m h4m h5m hclm hfit hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  rw [hlrm] at hf
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)
    hf ?_)
  · rw [hsplit, hframe, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm
      hprocm hvm.2.2.1]
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, hconf, hresf, roots, hcovf, hmapf, hno, data, hpure, hQ⟩
    apply SepWP.done hpcf hrunf
    intro hclf
    have hspaf : sf.spAligned = true := by simpa only [State.spAligned, hspf] using hspal
    have h19f : sf.readReg64 .x19 = vec := hcsf.1.trans h19m
    have h20f : sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) := hcsf.2.1.trans h20m
    have hstablef := heapU8GrowStable_trans hstablem
      (heapU8GrowStable_of_calleeSaved hcsf hprocf)
    have hcell : s0.sp - 56#64 = sf.sp + 8#64 := by rw [hspf, hspm]; bv_arith
    apply MultiPlacedLib.sepWP_of_other_block (j := 7) (by decide) hclf
    have ht := tierCVecU64_grow_return_preserved s0 sf vec oldData data capacity (max (2 * capacity) 4)
      hpcf hrunf hspaf h19f h20f hstablef
    have ht' : SepWP _ _ _ _
        (sepPost (fun sg => ProofLib.NonSyscallPreserved sf sg ∧
          sg.sp = sf.sp + 64#64 ∧ CalleeSavedPreserved s0 sg ∧
          sg.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sg)
          ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗ ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := memRegion (sm.sp - 48#64) 48 ∗
        (MallocngTightInitBlock γ 16).interp data
              (8 * max (2 * capacity) 4, oldBs.take (8 * max (2 * capacity) 4)) ∗
        MallocngEnv mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b) roots sf ∗
        stackFrameAt (sm.sp - 48#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hcell, hspf, hspm]
      dsimp only [MallocngTightInitBlock]
      sep_entail
    · intro sg Pg hpcg hrung hg
      rcases hg with ⟨⟨hvmt, hspg, hcsg, hlrg, hprocg⟩, hQg⟩
      have htail : MallocngProcPreserved sf sg := by
        have hfproc : MallocngProcPreserved s0 sf := by
          rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨?_, hcsg, hlrg, hprocg,
        (by unfold physPlusRw; rw [hvmt.2.2.2.2.1, rwBytes_congr (congrFun hvmt.2.1)]; exact hconf),
        (by simpa only [hvmt.2.2.2.2.1] using hresf), roots,
        heapRwCover_of_perm _ _ _ roots hcovf (congrFun hvmt.2.1),
        (by simpa only [hvmt.2.1] using hmapf),
        (by simpa only [MallocngNoOrphanMappings, hvmt.2.1, hvm.2.1] using hno),
        data, hpure, Entails.trans hQg ?_⟩
      · rw [hspg, hspf, hspm]
        bv_arith
      · rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b) roots sf sg htail hvmt.2.2.1]
        rw [hframe, hspf, hspm]
        dsimp only [MallocngTightInitBlock]
        sep_entail

end CaseStudies.AlloyRlp.Proofs
