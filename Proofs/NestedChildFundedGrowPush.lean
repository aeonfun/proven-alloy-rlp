module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedPendingPush
public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every real first/repeated growth call followed by the pending byte store.
The initialized prefix is retained, the input cursor does not move again, and
all resources needed by the next iteration are returned with exact accounting. -/
theorem nestedChild_grow_push_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData p tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcapacity : capacity ≤ n) (hlen : bs.length = capacity)
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (capacity, bs)) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value.toNat)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if remaining = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity bs.length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (capacity, bs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (newCapacity, bs ++ [value.toBitVec]) ∧
          (Q ⊢ heapU8LoopLocals s0.sp cursor data newCapacity (bs.length + 1) remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngTightInitBlock γ 16).interp data (newCapacity, bs ++ [value.toBitVec]) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedChildGrowBudget capacity bs b) roots sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      := by
  dsimp only
  have hroom : bs.length < max (2 * capacity) 8 := by omega
  have hnew : max (2 * capacity) 8 < 2^64 := by
    have hn := hfit.1
    change 64 * n + 256 ≤ 0x7fffffffffffeffe at hn
    omega
  have hg := nestedChild_grow_call_funded h n sInit γ s0 oldData tp brkStart capacity bs
    hWf b ivs hcapacity (by omega) hpc hrun hsp hcl hfit hcost hcount hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 372#64) hcl
  refine SepWP.weaken_pre (by unfold heapU8LoopLocals; try dsimp only [MallocngTightInitBlock]; sep_entail)
    (heapVecU8_seq_frame
      (F := ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bs.length) ∗
        ((s0.sp + 24#64) ↦₆₄ cursor) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec)) hg ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, hconm, hresm, roots, hcovm, hmapm, hnom, data, hwfm, hQ⟩
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = BitVec.ofNat 64 value.toNat := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 bs.length := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = s0.readReg64 .x21 := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have hmstable := nestedChildLoopStable_of_calleeSaved hspm hcsm hprocm
  have hp := nestedChild_pending_push_tight γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    sm value cursor data tp brkStart (max (2 * capacity) 8) remaining bs
    (nestedChildGrowBudget capacity bs b) roots hwfm hroom hnew hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h22m h20m
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (SepWP.mono hp (fun _ _ _ _ hp => hp)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    unfold heapU8LoopLocals
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hstablef, hvm, hwff, hR⟩
    have htail : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2.2.2
    refine SepWP.done hpcf hrunf ⟨h8f, h22f, h0f.trans h21m,
      nestedChildLoopStable_trans hmstable hstablef,
      (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconm),
      (by rw [hvm.2.2.2.2.1]; exact hresm), roots,
      heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvm.2.1),
      (by simpa only [hvm.2.1] using hmapm),
      tierCAllocator_noOrphan_trans hnom
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1),
      data, hwff, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    unfold heapU8LoopLocals
    dsimp only [MallocngTightInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
