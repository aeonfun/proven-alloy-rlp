module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorInflightCountBytes
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopCore
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Every reviewed initial heap has no inflight claims, so no caller-side
small-claim premise is required. -/
theorem tierCSmallClaims_initial {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt} (hw : MallocngWFInflight 0 base brkStart brk liveCost peakCost st) :
    TierCSmallClaims st := by
  intro g hg hc
  have hCl0 : totalClaimedSlots st = 0 := by have h := hw.inflight_wf; omega
  have hMem : SlotState.claimed ∈ g.slots.filter SlotState.isClaimed :=
    List.mem_filter.mpr ⟨hc, rfl⟩
  have hPos : 1 ≤ (g.slots.filter SlotState.isClaimed).length := List.length_pos_of_mem hMem
  have hIn : (g.slots.filter SlotState.isClaimed).length ∈
      st.groups.map (fun g => (g.slots.filter SlotState.isClaimed).length) := List.mem_map_of_mem hg
  have hLe := accounting_le_sum_of_mem hIn
  unfold totalClaimedSlots at hCl0
  omega

/-- A real root group introduces only a small-class claim. -/
theorem tierCSmallClaims_root {st : MallocngSt} (hOld : TierCSmallClaims st)
    (m mb : BitVec 64) (sc lastIdx maplen : Nat) (actB : BitVec 8) (hsc : sc < 48) :
    TierCSmallClaims (tierCRootGroupSt st m mb sc lastIdx maplen actB) := by
  intro g hg hc
  rcases List.mem_cons.mp hg with he | hg
  · subst g; exact hsc
  · exact hOld g hg hc

/-- Nested absorption replaces the parent claim by liveNested and introduces
only a small child claim; it cannot introduce a claimed large allocation. -/
theorem tierCSmallClaims_nested {st : MallocngSt} (hOld : TierCSmallClaims st)
    (m mb : BitVec 64) (sc lastIdx pIdx : Nat) (pg : GroupDesc) (actB : BitVec 8)
    (bs : List (BitVec 8)) (hpg : pg ∈ st.groups) (hsc : sc < 48) :
    TierCSmallClaims (tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs) := by
  intro g hg hc
  rcases List.mem_cons.mp hg with he | hg
  · subst g; exact hsc
  · obtain ⟨g0, hg0, he⟩ := List.mem_map.mp hg
    subst g
    by_cases hm : (g0.metaPtr == pg.metaPtr) = true
    · simp only [hm, ↓reduceIte] at hc ⊢
      rcases List.mem_or_eq_of_mem_set hc with hmem | hfalse
      · exact hOld pg hpg hmem
      · cases hfalse
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact hOld g0 hg0 hc

/-- The actual slot-pop successor creates a claim in its concrete small
class, preserving the same invariant for every unrelated group. -/
theorem tierCSmallClaims_pop {st : MallocngSt} (hOld : TierCSmallClaims st)
    (g : GroupDesc) (hsc : g.sc < 48) :
    TierCSmallClaims (tierCSlotClaimedState st g) := by
  intro g1 hg1 hc
  dsimp only [tierCSlotClaimedState, mkReplaceSlotSt] at hg1
  obtain ⟨g0, hg0, he⟩ := List.mem_map.mp hg1
  subst g1
  by_cases hm : (g0.metaPtr == g.metaPtr) = true
  · simpa only [hm, ↓reduceIte, mkReplaceSlotGroup] using hsc
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hOld g0 hg0 hc

/-- The reviewed current dynamic-byte allowance follows from the actual
small-claim flow invariant; no enlarged allowance is used during recursion. -/
theorem tierCSmallClaims_bytes {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hc : TierCSmallClaims st) :
    ((dynamicRootRegions st).map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * peakCost :=
  tierCAllocator_dynamic_bytes_inflight_bound hw hinflight hc

/-- Select a proved footprint from the current concrete heap and its
existing count invariant. Only internal facts already threaded by execution
are used; callers do not provide new allocator hypotheses. -/
theorem tierCSmallClaims_profile_bytes (h : HeapContext) (p : TierCFundingProfile)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hc : TierCSmallClaims st)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h p)
    (hcount : b.peakCount ≤ tierCFundingPeakCount h p) :
    ((dynamicRootRegions st).map Prod.snd).sum ≤ tierCFundingFootprint h p := by
  have hcoarse := tierCSmallClaims_bytes hw hinflight hc
  have hcoarse' := Nat.mul_le_mul_left MallocngLinearFactor hcost
  have htight := tierCAllocator_dynamic_bytes_inflight_count_bound hw hinflight hc
    (Nat.le_trans hi.2.1 hi.1) hi.2.2.2.2.1
  have hdiv := Nat.div_le_div_right (show 88 + 8 * b.peakCount ≤
    88 + 8 * tierCFundingPeakCount h p by omega) (c := 101)
  have hm := Nat.mul_le_mul_left 24576 hdiv
  have hl := hw.live_le_peak
  unfold tierCFundingFootprint tierCCountFootprint
  dsimp only
  split <;> omega

end CaseStudies.AlloyRlp.Proofs
