module

public import CaseStudies.AlloyRlp.Proofs.TierCAppendFundingResources
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoOrphanResources
public import CaseStudies.AlloyRlp.Proofs.TierCFundingResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option Elab.async false

/-- The actual failing-call heap supplies its count-refined byte bound.
This uses the exact retained environment, including arbitrary entry ownership. -/
theorem appendFailureEnvIvsAt_funding_bound {mpl : MultiPlacement} (h : HeapContext) (n : Nat)
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {s : State}
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n))
    (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (he : AppendFailureEnvIvsAt mpl b ivs s) :
    (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h (tierCU64DecodeFundingProfile n) := by
  rcases he with ⟨γ, tp, brkStart, hm⟩
  have hh := Satisfies.of_sep_right hm
  rcases SepProp.satisfies_iff.mp hh with ⟨heap, hheap, _⟩
  have hb := mallocngHeap_footprint_bound γ _ tp brkStart s.brk b ivs heap hheap
  have ht := mallocngHeap_ivs_tight_bound γ _ tp brkStart s.brk b ivs heap hheap
  have hc := Nat.mul_le_mul_left MallocngLinearFactor hcost
  have hd := Nat.mul_le_mul_left 24576 (Nat.div_le_div_right
    (show 88 + 8 * b.peakCount ≤
      88 + 8 * tierCFundingPeakCount h (tierCU64DecodeFundingProfile n) by omega) (c := 101))
  change (ivs.map Prod.snd).sum ≤ min _ _
  unfold tierCCountFootprint
  omega

/-- The allocator's tight terminal delta and refused request share one step
reserve. Count-refined current roots suffice for both physical and VA room. -/
theorem append_funding_tight_oom_false_of_cover (h : HeapContext) (n : Nat)
    (sInit sc sf : State) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak : Nat)
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n))
    (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h (tierCU64DecodeFundingProfile n))
    (hmapped : ∀ a, (sc.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hreq : request ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n))
    (hpeak : peak ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hphys : physPlusRw sf = physPlusRw sInit)
    (hcover : ∀ delta : List (BitVec 64 × Nat), delta.length ≤ 16 →
      (delta.map Prod.snd).sum ≤ MallocngTightStepBound request peak →
      (∀ a, (sf.mem.perm a).mapped = true →
        (sc.mem.perm a).mapped = true ∨ MallocngInIntervals delta a) →
      HeapRwCover sInit.mem sf.mem (ivs ++ delta))
    (ho : MallocngTightOomCond Syscall.standard request peak sc sf) : False := by
  rcases ho with ⟨_, _, _, delta, hdl, hds, hdc, hogap⟩
  obtain ⟨sz, hs, ha, hb, hjoint, hfail⟩ := hogap mallocngSanitizedSvc_standard
  have hstep := MallocngTightStepBound_le_stepBound request peak
  have hd : MallocngMappedDelta 16 (MallocngStepBound request peak) sc.mem sf.mem :=
    ⟨delta, hdl, Nat.le_trans hds hstep, hdc⟩
  have hgap := tierCFunding_resources_gap h (tierCU64DecodeFundingProfile n) sInit sc sf b ivs
    request peak sz hfit hcost hcount hlen hsum hmapped hreq hpeak hd hs ha (Nat.le_trans hb hstep)
  have hshort : sf.physMemAvail < sz := hfail.resolve_left (not_not_intro hgap)
  have hrw := heap_rwBytes_le_of_cover sInit.mem sf.mem (ivs ++ delta)
    (hcover delta hdl hds hdc)
  simp only [List.map_append, List.sum_append] at hrw
  have htotal : MallocngTightTotalBound request peak ≤
      tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) := by
    have he : MallocngTightTotalBound request peak = MallocngTightStepBound request peak := by
      rw [MallocngTightTotalBound_eq, MallocngTightStepBound_eq]
    rw [he]
    exact Nat.le_trans hstep (tierCFunding_stepBound_le h _ request peak hreq hpeak)
  have hreserve := hfit.2.1
  unfold physPlusRw at hphys
  unfold tierCFundingPhysicalReserve at hreserve
  omega

/-- Existing exact append failure history now excludes OOM under linear
funding, including spare entry capacity and arbitrary owned entry blocks. -/
theorem append_noOrphan_funding_oom_false [RlpTierCHeapPlaced] (ctx : HeapContext)
    (capacity length items : Nat) (s0 sf : State)
    (hc : tierCBlockCount [8 * capacity] ≤ ctx.budget.liveCount)
    (hk : tierCBlockCost [8 * capacity] ≤ ctx.budget.liveCost) (hl : length ≤ capacity)
    (hfit : TierCFundingResourcesFit ctx (tierCU64DecodeFundingProfile (items + 8 * capacity)) s0)
    (hphys : physPlusRw sf = physPlusRw s0)
    (hpn : ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals ctx.dynamicIvs a)
    (hfrozen : s0.mem.KeepsFrozen sf.mem)
    (hwritable : ∀ a p, s0.mem.perm a = some p → p ≠ Perm.rw → p.w = true →
      sf.mem.perm a = some Perm.rw → MallocngInIntervals ctx.dynamicIvs a)
    (ho : AppendActualNoOrphanOom tchMpl ctx capacity length items s0 sf) : False := by
  rcases ho with ⟨count, hn, request, peak, sc, ivs, _, _, hr, _, _, _, _, henv, heq, hno, ho⟩
  have hp := appendBudgetAfter_funding_peaks ctx capacity length items count hc hk hl hn
  have hs := appendFailureEnvIvsAt_funding_bound ctx (items + 8 * capacity) hp.2 hp.1 henv
  have hbounds := appendFailureEnvIvsAt_bounds henv
  have hreq := Nat.le_trans hr (appendLoopCapacityBound_funding_request capacity items)
  have hcover := append_mappedCover_of_noOrphan hfit.2.2.1 hno
  apply append_funding_tight_oom_false_of_cover ctx (items + 8 * capacity) s0 sc sf
    (appendBudgetAfter capacity length ctx.budget count) ivs request peak hfit hp.2 hp.1
    hbounds.1 hs hcover hreq (by omega) hphys ?_ ho
  intro delta _ _ hdc
  apply append_rwCover_of_protection hno hdc hpn hfrozen
  intro a p ha hn hw hrw
  have hfinal : (sf.mem.perm a).mapped = true := by rw [hrw]; rfl
  exact append_noOrphan_failure_delta hno hdc a hfinal
    (Or.inr (hwritable a p ha hn hw hrw))

end CaseStudies.AlloyRlp.Proofs
