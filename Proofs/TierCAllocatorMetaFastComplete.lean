module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFreeModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCallerState

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Common concrete result of every initialized fast metadata source. The
same current intervals/counts and every unrelated group/live authority survive;
physical conservation and permission coverage refer to the original entry. -/
def tierCAllocatorMetaFastPost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  ∃ after : MallocngSt,
    TierCAllocatorMetaCallerPreserved st after ∧ MallocngCountIvsWF b ivs after ∧ after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
    after.reservedMetas = sf.readReg64 .x0 :: st.reservedMetas ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
    sf.mem.perm = s0.mem.perm ∧ MallocngNoOrphanMappings ivs ivs s0.mem sf.mem ∧
    (Q ⊢ stackFrame s0 80 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after)

/-- Every initialized original fast entry, including arbitrary circular list
lengths and the exhausted-free-list bump fallback. All paths run the actual
instructions through full ABI/RET and rebuild full concrete WF/core, with no
allocator premise, syscall assumption or physical reserve. -/
theorem tierCAllocatorVm_meta_fast_complete [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 1#32)
    (hfast : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st)
      (tierCAllocatorMetaFastPost s0 inflight γ brkStart b ivs st) := by
  dsimp only
  cases hf : st.freeMetas with
  | nil =>
    have hc : st.ctx.availMetaCount ≠ 0#64 := hfast.resolve_left (fun hn => hn hf)
    have hcall := tierCAllocatorVm_meta_bump_model s0 inflight γ brkStart
      b.liveCost b.peakCost st hw hinit hf hc hpc hrun hsp hcl
    refine SepWP.mono hcall ?_ (by wp_close_oom_default)
    intro sf Q _ _ ⟨⟨h0, hsp, hcs, hproc, hperm, hphys, hbrk⟩, he⟩
    refine ⟨tierCAllocatorMetaAfterBump st, (by constructor <;> rfl), tierCAllocatorMetaAfterBump_counts hi, rfl, rfl, ?_, hsp, hcs, hproc, hbrk, ?_, ?_, hperm, ?_, ?_⟩
    · rw [h0]; rfl
    · unfold physPlusRw
      rw [hphys, rwBytes_congr (congrFun hperm)]
    · exact heapRwUpgrade_of_perm s0.mem sf.mem ivs (congrFun hperm)
    · intro a hm hsrc
      rcases hsrc with hnew | hin
      · rw [hperm] at hm
        rw [hm] at hnew
        contradiction
      · exact hin
    · simpa only [h0] using he
  | cons fm0 rest =>
    cases rest with
    | nil =>
      have hcall := tierCAllocatorVm_meta_singleton_model s0 inflight γ brkStart
        b.liveCost b.peakCost st fm0 hw hinit hf hpc hrun hsp hcl
      refine SepWP.mono hcall ?_ (by wp_close_oom_default)
      intro sf Q _ _ ⟨⟨h0, hsp, hcs, hproc, hperm, hphys, hbrk⟩, he⟩
      refine ⟨tierCAllocatorMetaAfterSingleton st fm0, (by constructor <;> rfl), tierCAllocatorMetaAfterSingleton_counts hi, rfl, rfl, ?_, hsp, hcs, hproc, hbrk, ?_, ?_, hperm, ?_, ?_⟩
      · rw [h0]; rfl
      · unfold physPlusRw
        rw [hphys, rwBytes_congr (congrFun hperm)]
      · exact heapRwUpgrade_of_perm s0.mem sf.mem ivs (congrFun hperm)
      · intro a hm hsrc
        rcases hsrc with hnew | hin
        · rw [hperm] at hm
          rw [hm] at hnew
          contradiction
        · exact hin
      · simpa only [h0] using he
    | cons fm1 rest =>
      cases rest with
      | nil =>
        have hcall := tierCAllocatorVm_meta_pair_model s0 inflight γ brkStart
          b.liveCost b.peakCost st fm0 fm1 hw hinit hf hpc hrun hsp hcl
        refine SepWP.mono hcall ?_ (by wp_close_oom_default)
        intro sf Q _ _ ⟨⟨h0, hsp, hcs, hproc, hperm, hphys, hbrk⟩, he⟩
        refine ⟨tierCAllocatorMetaAfterPair st fm0 fm1, (by constructor <;> rfl), tierCAllocatorMetaAfterPair_counts hi, rfl, rfl, ?_, hsp, hcs, hproc, hbrk, ?_, ?_, hperm, ?_, ?_⟩
        · rw [h0]; rfl
        · unfold physPlusRw
          rw [hphys, rwBytes_congr (congrFun hperm)]
        · exact heapRwUpgrade_of_perm s0.mem sf.mem ivs (congrFun hperm)
        · intro a hm hsrc
          rcases hsrc with hnew | hin
          · rw [hperm] at hm
            rw [hm] at hnew
            contradiction
          · exact hin
        · simpa only [h0] using he
      | cons fm2 tail =>
        let mid := (fm2 :: tail).dropLast
        let fmLast := (fm2 :: tail).getLast nofun
        have hfree : st.freeMetas = fm0 :: fm1 :: (mid ++ [fmLast]) := by
          rw [hf]
          exact congrArg (fm0 :: fm1 :: ·)
            (List.dropLast_concat_getLast (l := fm2 :: tail) nofun).symm
        have hcall := tierCAllocatorVm_meta_long_model s0 inflight γ brkStart
          b.liveCost b.peakCost st fm0 fm1 fmLast mid hw hinit hfree hpc hrun hsp hcl
        refine SepWP.mono hcall ?_ (by wp_close_oom_default)
        intro sf Q _ _ ⟨⟨h0, hsp, hcs, hproc, hperm, hphys, hbrk⟩, he⟩
        refine ⟨tierCAllocatorMetaAfterLong st fm0 fm1 fmLast mid, (by constructor <;> rfl), tierCAllocatorMetaAfterLong_counts hi, rfl, rfl, ?_, hsp, hcs, hproc, hbrk, ?_, ?_, hperm, ?_, ?_⟩
        · rw [h0]; rfl
        · unfold physPlusRw
          rw [hphys, rwBytes_congr (congrFun hperm)]
        · exact heapRwUpgrade_of_perm s0.mem sf.mem ivs (congrFun hperm)
        · intro a hm hsrc
          rcases hsrc with hnew | hin
          · rw [hperm] at hm
            rw [hm] at hnew
            contradiction
          · exact hin
        · simpa only [h0] using he

end CaseStudies.AlloyRlp.Proofs
