module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendFit
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorOwnedReserve
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A complete successful real word-decoder iteration for every current
capacity, including all scalar widths and first/repeated funded growth.
Current physical reserves derive from the actual owned environment; exact
initialized tight16 ownership and current resource roots survive each case. -/
theorem tierCVecU64_append_step_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (vec p data tp brkStart : BitVec 64) (capacity used : Nat)
    (bs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : used ≤ n)
    (hlen : bs.length = 8 * used) (hroom : used ≤ capacity) (hcap : 8 * capacity < 2^64)
    (hwf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcountB : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hcon : physPlusRw s0 = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let remaining := ((first :: tail).drop consumed).length
    let nextCapacity := tierCU64AppendNextCapacity capacity used
    let nextBudget := tierCU64AppendNextBudget capacity used bs b
    let stored := bs ++ unpack64 (BitVec.ofNat 64 value)
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p data capacity used (first :: tail).length ∗
        inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 used ∧ tierCU64AppendStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ newData : BitVec 64, (MallocngTightInitBlock γ 16).pureWf newData (8 * nextCapacity, stored) ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) newData
              nextCapacity (used + 1) remaining ∗ inputBytes p (first :: tail) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp newData (8 * nextCapacity, stored) ∗
            MallocngEnv mallocngIface γ A tp brkStart nextBudget roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) := by
  dsimp only
  apply TierCRealloc.sepWP_pure_of_sat (φ := 2 * tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ s0.physMemAvail)
    (fun R hm => tierCAllocator_owned_funding_reserves h (tierCU64DecodeFundingProfile n) sInit s0 γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart b ivs
      (tierCU64AppendLocals s0.sp vec p data capacity used (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (8 * capacity, bs)) ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗ R)
      hfit hcost hcountB hcon hcov (Satisfies.mono (by dsimp only [MallocngTightInitBlock]; sep_entail) hm))
  intro hReserve
  by_cases he : used = capacity
  · have hn : ¬used < capacity := by omega
    simp only [tierCU64AppendNextCapacity, tierCU64AppendNextBudget, hn, ↓reduceIte]
    have hg := tierCVecU64_append_full_item_funded γ h n sInit s0 first tail value consumed
      vec p data tp brkStart capacity bs b ivs hwf ho hfit (by omega) (by omega) hb
      hpc hrun hsp hx2 hx21 hx8 hcl hcost hcountB hcon hcov hmap
    refine SepWP.mono (SepWP.weaken_pre (by rw [he]; sep_entail) hg) ?_
    rintro sf Q _ _ ⟨h8f, h22f, hstable, hconf, hresf, roots, hcovf, hmapf, hno, newData, hwf', hQ⟩
    exact ⟨h8f, by simpa only [he] using h22f, hstable, hconf, hresf,
      roots, hcovf, hmapf, hno, newData, hwf', by simpa only [he] using hQ⟩
  · have hr : used < capacity := by omega
    have hp : capacity ≠ 0 := by omega
    simp only [tierCU64AppendNextCapacity, tierCU64AppendNextBudget, hr, ↓reduceIte]
    have hi := tierCVecU64_append_item_tight γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      s0 first tail value consumed vec p data tp brkStart capacity used bs b ivs
      ho hlen hr hcap (hwf hp) hb hpc hrun hsp hx2 hx8
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hi
      (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [hp, ↓reduceIte]
      try dsimp only [MallocngTightInitBlock]
      sep_entail
    · rintro sf R _ _ ⟨Q, ⟨h8f, h22f, hstable, hvm, hwf', hQ⟩, hR⟩
      refine ⟨h8f, h22f, hstable,
        (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hcon),
        (by rw [hvm.2.2.2.2.1]; omega), ivs,
        heapRwCover_of_perm _ _ _ ivs hcov (congrFun hvm.2.1),
        (by simpa only [hvm.2.1] using hmap),
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1),
        data, hwf', Entails.trans hR ?_⟩
      apply Entails.trans (sepConj_mono_left hQ)
      try dsimp only [MallocngTightInitBlock]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
