module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootAccounting
import VerifiedLibraries.Mallocng.Proofs.Cost.UsageBound

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The concrete empty active class bounds its actual usage by the current
reviewed peak count and the proved internal inflight allowance. -/
theorem tierCAllocatorGroup_usage_bound
    {inflight sc : Nat} {base brkStart brk : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hinflight : inflight ≤ 6)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64) :
    (st.ctx.usageByClass.getD sc 0#64).toNat ≤ b.peakCount + 6 := by
  have hu : sc < st.ctx.usageByClass.length := by rw [hw.ctx_lens.2.1]; exact hsc
  have hc : totalLiveCount st ≤ b.peakCount := Nat.le_trans hi.2.1 hi.1
  have hUse := Cost.usage_le_peak_add_six_of_active_zero hw hu hAct0 hc hinflight
  simpa only [List.getD, List.getElem?_eq_getElem hu, Option.getD_some] using hUse

/-- Actual usage-indexed mapping selection preserves the reviewed class
bound after absorbing the root; it needs no independent group-size allowance. -/
theorem tierCRootGroupSt_reviewed_group_bound
    {inflight sc : Nat} {base brkStart brk m mb : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    {lastIdx maplen : Nat} {actB : BitVec 8}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hinflight : inflight ≤ 6)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hLen : maplen * 4096 ≤ Cost.rootBytesAt sc (st.ctx.usageByClass.getD sc 0#64).toNat) :
    Cost.GroupsGrpBound (b.peakCount + 6)
      (tierCRootGroupSt st m mb sc lastIdx maplen actB).groups := by
  have hu := tierCAllocatorGroup_usage_bound hw hi hsc hinflight hAct0
  exact tierCRootGroupSt_group_bound st m mb sc lastIdx maplen (b.peakCount + 6) actB
    hi.2.2.2.2.2 (Nat.le_trans hLen (Cost.rootBytesAt_le_grpMax sc hu))

end CaseStudies.AlloyRlp.Proofs
