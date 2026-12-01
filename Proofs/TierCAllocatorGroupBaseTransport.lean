module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupBaseJoin

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Rebase a complete group result across an actual slot-link transition.
The existing state-preservation and unchanged claim-count facts are proved
by those machine blocks, not new assumptions on any public export. -/
theorem tierCAllocatorGroupBasePost_transport [RlpTierCHeapPlaced]
    {h : HeapContext} {n : TierCFundingProfile} {sInit sOrig s0 sf : State} {inflight : Nat}
    {γ : GhostName} {brkStart : BitVec 64} {b : MallocngBudget} {st st1 : MallocngSt}
    {errno : BitVec 32} {sc req : Nat} {Frame Q : SepProp}
    (hp : AllocSlotStPres sc st st1) (hCl : totalClaimedSlots st1 = totalClaimedSlots st)
    (hr : tierCAllocatorGroupBasePost h n sInit sOrig s0 inflight γ brkStart b st1 errno sc req Frame sf Q) :
    tierCAllocatorGroupBasePost h n sInit sOrig s0 inflight γ brkStart b st errno sc req Frame sf Q := by
  have hRoots := hp.2.2.2.2.2.1
  rcases hp with ⟨hRes, hLive, hCost, hCount, _, _, hActiveLen, hLower, _⟩
  rcases hr with ⟨after, cg, hsp, hproc, hvec, h0, hlr, hregs, hw, hi, hs,
    hCostF, hCountF, hLiveF, hResF, hcg, hsc, hslots, hfit, hclaim, hActive,
    hLenF, hLowerF, hClF, hCon, hCov, hMap, hBytes, hReserve, hNo, hTail⟩
  refine ⟨after, cg, hsp, hproc, hvec, h0, hlr, hregs, hw, hi, hs,
    hCostF.trans hCost, hCountF.trans hCount, hLiveF.trans hLive, hResF.trans hRes,
    hcg, hsc, hslots, hfit, hclaim, hActive, hLenF.trans hActiveLen, ?_, ?_, hCon, hCov, hMap, hBytes, hReserve, (by rw [← hRoots]; exact hNo), hTail⟩
  · intro k hk hk1 hk0
    have hkMid : k < st1.ctx.active.length := hActiveLen.symm ▸ hk0
    exact (hLowerF k hk hk1 hkMid).trans (hLower k hk hkMid hk0)
  · rw [hClF, hCl]

end CaseStudies.AlloyRlp.Proofs
