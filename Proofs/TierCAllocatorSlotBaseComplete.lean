module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotNewBase
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotFastResult
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotReuseResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Recover the actual active group from full current concrete WF. The head
lookup is proved, not an independent pointer-validity hypothesis. -/
theorem tierCAllocator_slot_head {inflight sc : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hsc : sc < 48) {ha : sc < st.ctx.active.length} (hNe : st.ctx.active[sc]'ha ≠ 0#64) :
    ∃ g ∈ st.groups, g.sc = sc ∧
      ∀ ha' : sc < st.ctx.active.length, st.ctx.active[sc]'ha' = g.metaPtr := by
  have hl : sc < st.activeLists.length := hw.ctx_lens.2.2.2.2.2 ▸ hsc
  have hAct := hw.active_wf sc ha hl
  cases hMs : st.activeLists[sc]'hl with
  | nil =>
    have h0 : st.ctx.active[sc]'ha = 0#64 := by simpa [hMs, CircularDllWf] using hAct.2.1
    exact False.elim (hNe h0)
  | cons m tl =>
    obtain ⟨g, hg, rfl, hGsc⟩ := hAct.1 m (hMs ▸ List.mem_cons_self ..)
    have hFind := slot_findGroupByMeta_eq_of_mem hw.groups_nodup.1 hg
    have hDll := hAct.2.1
    rw [hMs] at hDll
    simp only [List.filterMap_cons, hFind, Option.map_some, CircularDllWf] at hDll
    exact ⟨g, hg, hGsc, fun _ => hDll.1⟩

/-- Base of the actual alloc_slot recursion from its original entry. Every
null/available/reused/singleton path and every real metadata/count/root branch
returns with arbitrary original scratch restored and full reviewed current
resources. Class>=20 is the internal recursion base, not a public restriction.
No allocation-success or allocator premise is used on this real machine body. -/
theorem tierCAllocatorVm_slot_base_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 5) (hSmall : TierCSmallClaims st)
    (hge : 20 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 240 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno Frame)
      (fun _ => ⌜False⌝) := by
  have ha : sc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc
  by_cases hHead0 : st.ctx.active[sc]'ha = 0#64
  · exact tierCAllocatorVm_slot_new_base h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
      hw hi hinflight hSmall hge hsc hReq (Or.inl (fun _ => hHead0)) h0 h1 hbrkStart hpc hrun hal
      hcl hf hcost hcount hsum hconserve hcover hmapped
  · obtain ⟨g, hg, hGsc, hHead⟩ := tierCAllocator_slot_head hw hsc hHead0
    by_cases hAv : g.availMask = 0#32
    · by_cases hReuse : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr
      · exact tierCAllocatorVm_slot_reuse_result h n sInit s0 inflight sc req γ brkStart b ivs st g errno Frame
          hw hi (by omega) hSmall hsc hReq hg hGsc hAv hReuse hHead h0 h1 hbrkStart hpc hrun hal
          hcl hf hcost hcount hsum hconserve hcover hmapped
      · have hFr : g.freedMask = 0#32 := Classical.byContradiction (fun h => hReuse (Or.inl h))
        have hNext : g.next = g.metaPtr := Classical.byContradiction (fun h => hReuse (Or.inr h))
        exact tierCAllocatorVm_slot_new_base h n sInit s0 inflight sc req γ brkStart b ivs st errno Frame
          hw hi hinflight hSmall hge hsc hReq (Or.inr ⟨g, hg, hGsc, hAv, hFr, hNext, hHead⟩)
          h0 h1 hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
    · exact tierCAllocatorVm_slot_fast_result h n sInit s0 inflight sc req γ brkStart b ivs st g errno Frame
        hw hi (by omega) hSmall hsc hReq hg hGsc hAv hHead h0 h1 hbrkStart hpc hrun hal
        hcl hf hcost hcount hsum hconserve hcover hmapped

end CaseStudies.AlloyRlp.Proofs
