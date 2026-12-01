module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorInflightRootCount

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Concrete root publication retains the exact reviewed CountIvs invariant
at the original budget, including during recursive allocation with pending
metadata/claimed slots. The new interval is charged exactly once, and its
class bound comes from actual current usage and selected mapping length. -/
theorem tierCRootGroupSt_countIvs
    {inflight sc : Nat} {base brkStart brk m mb : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    {lastIdx maplen : Nat} {actB : BitVec 8}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hwAfter : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost
      (tierCRootGroupSt st m mb sc lastIdx maplen actB))
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hinflight : inflight ≤ 6)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hLen : maplen * 4096 ≤ Cost.rootBytesAt sc (st.ctx.usageByClass.getD sc 0#64).toNat) :
    let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
    MallocngCountIvsWF b (dynamicRootRegions after) after := by
  dsimp only
  let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
  have hLive : totalLiveCount after = totalLiveCount st := by
    simp [after, totalLiveCount, tierCRootGroupSt, tierCRootGroup, newGroupSlots, slotLiveCount]
  have hMeta : after.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 := hi.2.2.2.2.1
  have hLiveLe : totalLiveCount after ≤ b.liveCount := hLive.symm ▸ hi.2.1
  have hBound := tierCAllocator_dynamic_roots_inflight_bound hwAfter (by omega)
    (Nat.le_trans hLiveLe hi.1) hMeta
  have hGroups := tierCRootGroupSt_reviewed_group_bound (m := m) (mb := mb) (lastIdx := lastIdx) (actB := actB) hw hi hsc hinflight hAct0 hLen
  exact ⟨hi.1, hLiveLe, rfl, hBound, hMeta, hGroups⟩

end CaseStudies.AlloyRlp.Proofs
