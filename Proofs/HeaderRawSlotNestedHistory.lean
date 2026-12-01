module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedFull
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotGroupPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Composition data for the real nested-return suffix. Every field is
derived from actual metadata/count history and a returned parent caller post. -/
structure RawSlotNestedHistory (entry parent : State) (st0 st : MallocngSt)
    (m : BitVec 64) (sc peakCount : Nat) : Prop where
  reserved : st.reservedMetas = m :: st0.reservedMetas
  relative : st.liveMap = st0.liveMap ∧ totalLiveEffCost st = totalLiveEffCost st0 ∧
    totalLiveCount st = totalLiveCount st0 ∧
    st.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101)
  lowActive : ∀ k, k < sc → ∀ hk1 : k < st.ctx.active.length,
    ∀ hk0 : k < st0.ctx.active.length, st.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0
  activeZero : (∀ h : sc < st0.ctx.active.length, st0.ctx.active[sc]'h = 0#64) →
    ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64
  noOrphan : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st) entry.mem parent.mem
  delta : MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1))
    (allocSlotPlacedByteBound sc peakCount) entry.mem parent.mem
  groups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
    Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st.groups
  process : MallocngProcPreserved entry parent

/-- Original metadata/count execution, actual permission-preserving nested
request preparation, and the parent's returned caller fields give all of
the suffix's history obligations. No new allocator interface assumption or
normal/terminal outcome is introduced. -/
theorem raw_slot_nested_history [RlpRawPlaced]
    {entry sm sr count call parent : State} {st0 st1 st2 : MallocngSt} {m : BitVec 64}
    {sc pSc needed pIdx peakCount : Nat}
    (h : RawSlotGroupCountHistory entry sm sr count st0 st1 m sc peakCount)
    (hp : RawSlotPureStatePres count call)
    (hLt : sc < pSc) (hDepth : allocSlotDepthBound pSc + 1 ≤ allocSlotDepthBound sc)
    (hSc1 : sc < st1.ctx.active.length)
    (hf : RawSlotFullFields pSc needed peakCount st1 st2 call parent pIdx) :
    RawSlotNestedHistory entry parent st0 st2 m sc peakCount := by
  rcases hf with ⟨hProc, hRes, hLive, hCost, hCount, hMa, hLow, _, _, _, hNo, hDelta, hGroups⟩
  obtain ⟨hu, cnt, hc⟩ := h.count
  have hcp := hc.2.2.2.2.2.2.2.2.2.1
  have hperm : call.mem.perm = sr.mem.perm := hp.2.2.trans hcp.2.2
  have hentry : sm.mem.perm = entry.mem.perm := by rw [h.entryCall.2.2.1]
  have hNoMeta : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st1)
      entry.mem call.mem := by
    intro a ha hs
    exact h.noOrphan a (by simpa only [hperm] using ha) (by simpa only [hentry] using hs)
  have hdMeta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) entry.mem sr.mem :=
    mappedDelta_perm_left hentry h.delta
  have hEffMeta : totalLiveEffCost st1 = totalLiveEffCost st0 := by
    unfold totalLiveEffCost
    rw [h.caller.groups]
  refine ⟨hRes.trans h.caller.reserved,
    ⟨hLive.trans h.caller.liveMap, hCost.trans hEffMeta, hCount.trans h.caller.liveCount,
      by have := h.caller.metaAreas; omega⟩,
    ?_, ?_, mallocngNoOrphanMappings_trans hNoMeta hNo,
    nested_mappedDelta_combine hDepth hdMeta hperm hDelta rfl, ?_,
    MallocngProcPreserved.trans h.entryCall.2.1.1.1
      (MallocngProcPreserved.trans h.metadata.2.2.1
        (MallocngProcPreserved.trans hcp.1.1 (MallocngProcPreserved.trans hp.1.1 hProc)))⟩
  · intro k hk hk2 hk0
    have hk1 : k < st1.ctx.active.length := by
      have h0 : k < st0.ctx.active.length := hk0
      simpa only [h.caller.active] using h0
    have heq := hLow k (by omega) hk2 hk1
    simpa only [h.caller.active] using heq
  · intro hz hi
    have heq := hLow sc hLt hi hSc1
    simpa only [h.caller.active] using heq.trans (by simpa only [h.caller.active] using hz (h.caller.active ▸ hSc1))
  · intro hCl U hUle hU
    have hCl1 : totalClaimedSlots st1 = 0 := by
      unfold totalClaimedSlots
      rw [h.caller.groups]
      exact hCl
    have hU1 : Cost.GroupsGrpBound U st1.groups := by rw [h.caller.groups]; exact hU
    exact hGroups hCl1 U hUle hU1

end CaseStudies.AlloyRlp.Proofs.Raw
