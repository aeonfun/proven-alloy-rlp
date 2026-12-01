module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedGrowCall
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedAfterGrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual full-capacity outer insertion: the real grow-one BL,
first malloc/repeated realloc, both saved frames, RawVec rewrite, growth
backedge and pending Rust descriptor store. All prior descriptor bytes survive;
child allocations may be framed. No allocator success is assumed. -/
theorem nestedVec_grow_insert_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (values : List UInt8) (a : TierCAllocation) (p oldData tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (24 * capacity, bytes))
    (hlen : bytes.length = 24 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 capacity)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcountB : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let stored := bytes ++ nestedDecodedRustBytes [(values, a)]
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      ((nestedVecLoopLocals s0.sp p oldData capacity capacity remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (24 * capacity, bytes)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (capacity + 1) ∧
        nestedVecLoopStable s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
          (MallocngTightInitBlock γ 16).pureWf data (24 * newCapacity, stored) ∧
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (capacity + 1) remaining ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data (24 * newCapacity, stored) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      := by
  dsimp only
  have hcall := nestedVec_grow_call_funded h n sInit γ s0 oldData tp brkStart capacity bytes hWf b ivs
    hcount (by omega) hpc hrun hsp hcl hfit hcost hcountB hconserve hcover hmapped
  dsimp only at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 448#64) hcl
  refine SepWP.weaken_pre (by unfold nestedVecLoopLocals; sep_entail)
    (heapVecU8_seq_frame (F := ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining)) hcall ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, hconm, hresm, roots, hcovm, hmapm, hnom, data, hwfm, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = 24#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = BitVec.ofNat 64 a.capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = BitVec.ofNat 64 values.length := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h26m : sm.readReg64 .x26 = a.data := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hn := nestedOuter_grow_resources_refined h n capacity sInit hfit hcount
  have hsize : 24 * max (2 * capacity) 4 < 2^64 := by
    have hq := hn.2.2.2
    unfold MallocngMaxAllocSize at hq
    omega
  have hroom : capacity < max (2 * capacity) 4 := by omega
  have ht := nestedVec_after_grow_push_tight γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) sm
    values a p data tp brkStart (max (2 * capacity) 4) capacity remaining bytes
    (nestedOuterGrowBudget capacity bytes b) roots hlen hwfm hroom hsize hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h20m h23m h24m h25m h26m
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · rw [hspm]
    unfold nestedVecLoopLocals
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h24f, hstablef, hvmf, hwff, hR⟩, hframe⟩
    have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hstable : nestedVecLoopStable s0 sf := by
      unfold nestedVecLoopStable nestedVecPushStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    refine ⟨h24f, hstable,
      (by unfold physPlusRw; rw [hvmf.2.2.2.2.1, rwBytes_congr (congrFun hvmf.2.1)]; exact hconm),
      roots, heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvmf.2.1),
      (by simpa only [hvmf.2.1] using hmapm),
      tierCAllocator_noOrphan_trans hnom
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvmf.2.1),
      data, hwff, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    dsimp only [MallocngTightInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
