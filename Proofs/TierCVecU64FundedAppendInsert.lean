module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendPush
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete funded growth and pending-word insertion through the actual
next-item/end branch, retaining initialized tight16 ownership and exact
current heap/resource roots for the next decoder operation. -/
theorem tierCVecU64_append_grow_insert_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec value p oldData tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bytes : List (BitVec 8))
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (8 * capacity, bytes))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length = 8 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx20 : s0.readReg64 .x20 = value)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcountB : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hcon : physPlusRw s0 = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let stored := bytes ++ unpack64 value
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity capacity remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, bytes)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        tierCU64AppendStable s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
          (MallocngTightInitBlock γ 16).pureWf data (8 * newCapacity, stored) ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec p data newCapacity (capacity + 1) remaining ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data (8 * newCapacity, stored) ∗
            MallocngEnv mallocngIface γ A tp brkStart (tierCU64GrowBudget capacity bytes b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCVecU64_append_grow_call_funded h n sInit γ s0 vec oldData tp brkStart capacity bytes hWf
    b ivs hcount (by omega) hpc hrun hsp hx2 hcl hfit hcost hcountB hcon hcov hmap
  dsimp only at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 516#64) hcl
  refine SepWP.weaken_pre (by unfold tierCU64AppendLocals; sep_entail)
    (heapVecU8_seq_frame (F := ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 8#64) ↦₆₄ p) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining)) hcall ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, hconm, hresm, roots, hcovm, hmapm, hno, data, hpure, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = value := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = vec := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = s0.readReg64 .x0 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hn := tierCVecU64_grow_funding_resources h n capacity sInit hfit hcount
  have hsize : 8 * max (2 * capacity) 4 < 2^64 := by
    have hq := hn.2.2.2
    unfold MallocngMaxAllocSize at hq
    omega
  have hroom : capacity < max (2 * capacity) 4 := by omega
  have ht := tierCVecU64_append_after_grow_tight γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) sm
    (s0.readReg64 .x0) vec value p data tp brkStart (max (2 * capacity) 4) capacity remaining bytes
    (tierCU64GrowBudget capacity bytes b) roots hlen hroom hsize hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h22m h20m h21m h23m
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · rw [hspm]
    unfold tierCU64AppendLocals
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h8f, h22f, hstablef, hvmf, hR⟩, hframe⟩
    have hprocf : MallocngProcPreserved sm sf := by
      rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    have hstable : tierCU64AppendStable s0 sf := by
      unfold tierCU64AppendStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    have hwf : (MallocngTightInitBlock γ 16).pureWf data
        (8 * max (2 * capacity) 4, bytes ++ unpack64 value) :=
      ⟨hpure.1, hpure.2.1, hpure.2.2.1, by simp only [List.length_append, unpack64_length]; omega⟩
    refine ⟨h8f, h22f, hstable,
      (by unfold physPlusRw; rw [hvmf.2.2.2.2.1, rwBytes_congr (congrFun hvmf.2.1)]; exact hconm),
      (by simpa only [hvmf.2.2.2.2.1] using hresm), roots,
      heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvmf.2.1),
      (by simpa only [hvmf.2.1] using hmapm),
      (by simpa only [MallocngNoOrphanMappings, hvmf.2.1] using hno), data, hwf,
      Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    dsimp only [MallocngTightInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
