module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAlignedHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The real available-bit pop replaces a free slot by one claim. The exact
increase follows from the actual available bit and current concrete WF. -/
theorem tierCSlotClaimedState_claimed
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt} {g : GroupDesc}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hAv : g.availMask ≠ 0#32) :
    totalClaimedSlots (tierCSlotClaimedState st g) = totalClaimedSlots st + 1 := by
  let idx := ctz32DeBruijn g.availMask
  let av := g.availMask - ((-g.availMask) &&& g.availMask)
  let g1 := mkReplaceSlotGroup g idx av .claimed
  have hIdx : idx < g.slots.length := (claimFreeAvailInflight_absorb hw hg hAv).1
  obtain ⟨_, hIdx32, _, hIso, _, hSet, _, _⟩ := ctz32DeBruijn_spec hAv
  have hBit := (bit32_sub_pow2_props idx hIdx32 g.availMask hIso hSet).1
  have hSlot : g.slots[idx]'hIdx = .freeAvail :=
    ((hw.groups_wf g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hIdx).2.1.mp hBit
  have hG := AlignedH1.replaceGroupByMeta_map_sum hw.groups_nodup.1 hg
    (fun u => (u.slots.filter SlotState.isClaimed).length) (g1 := g1)
  have hS := AlignedH1.list_set_filter_len g.slots hIdx .claimed SlotState.isClaimed
  rw [hSlot] at hS
  unfold totalClaimedSlots
  simp only [tierCSlotClaimedState, mkReplaceSlotSt, replaceGroup, AlignedH1.replaceGroupByMeta,
    g1, idx, av, mkReplaceSlotGroup, SlotState.isClaimed, Bool.false_eq_true, ↓reduceIte] at hG hS ⊢
  omega

theorem tierCSlotClaimedState_small {st : MallocngSt} (hOld : TierCSmallClaims st)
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


end CaseStudies.AlloyRlp.Proofs
