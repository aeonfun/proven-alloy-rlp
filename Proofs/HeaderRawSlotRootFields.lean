module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- The full stock caller fields of the actually constructed root group.
Metadata history is explicit; exact mapping, returned index and the claimed
zero slot are supplied by the proved actual root execution. -/
theorem raw_slot_root_full_fields
    {entry root sf : State} {st0 st : MallocngSt} {m mb : BitVec 64}
    {sc req cnt len peakCount : Nat} {actB seq : BitVec 8}
    {unmap bounces : List (BitVec 8)} (hscU : sc < st.ctx.usageByClass.length)
    (hscA : sc < st.ctx.active.length) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hRel : st.liveMap = st0.liveMap ∧ totalLiveEffCost st = totalLiveEffCost st0 ∧
      totalLiveCount st = totalLiveCount st0 ∧
      st.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101))
    (hActLow : ∀ k, k < sc → ∀ hk1 : k < st.ctx.active.length,
      ∀ hk0 : k < st0.ctx.active.length, st.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0)
    (hNo : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st) entry.mem root.mem)
    (hDelta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) entry.mem root.mem)
    (hGroups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
      Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st.groups)
    (hUse : totalClaimedSlots st0 = 0 → (st.ctx.usageByClass[sc]'hscU).toNat ≤ peakCount)
    (hUse6 : (st.ctx.usageByClass[sc]'hscU).toNat ≤ peakCount + 6)
    (hProc : MallocngProcPreserved entry root) (h0 : sf.readReg64 .x0 = 0#64)
    (hOk : RootMmapParamsOk sc cnt len) (hRq : cnt = 1 → req + 20 ≤ len)
    (hRB : len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat)
    (hMap : RawSlotRootMapping root sf mb len)
    (hEff : totalLiveEffCost (rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB
      (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU) = totalLiveEffCost st)
    (hCount : totalLiveCount (rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB
      (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU) = totalLiveCount st)
    (hZero : ∀ a, InRegion ((rawSlotRootGroup m mb sc (cnt - 1) (len / 4096) actB).slotStart 0)
      (rawSlotRootGroup m mb sc (cnt - 1) (len / 4096) actB).stride a →
      (rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB
        (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU).byteVal a = 0#8) :
    RawSlotFullFields sc req peakCount st0
      (rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB
        (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU) entry sf 0 := by
  let next := rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB
    (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU
  let g := rawSlotRootGroup m mb sc (cnt - 1) (len / 4096) actB
  have hlo : 1 ≤ cnt := hOk.1
  have hmp : len / 4096 * 4096 = len := Nat.div_mul_cancel hOk.2.2.2.1
  have hMapPos : 0 < len / 4096 := by have := hOk.2.2.1; omega
  have hlenG : len ≤ Cost.mallocngRootGroupBoundAt peakCount :=
    Cost.le_mallocngRootGroupBoundAt hsc hUse6 hRB hOk.2.2.2.2.1
  have hOrph : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions next)
      entry.mem sf.mem := by
    have hn := mallocngNoOrphanMappings_trans hNo (hMap.2.2.2.2.2.2.2.2.2.2.2.2 (dynamicRootRegions st))
    intro a hm hs
    obtain ⟨r, hr, ha⟩ := hn a hm hs
    refine ⟨r, ?_, ha⟩
    apply raw_slot_root_roots st m mb sc (cnt - 1) (len / 4096) actB
      (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU hMapPos
    simpa only [hmp] using hr
  have hd : MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1))
      (allocSlotPlacedByteBound sc peakCount) entry.mem sf.mem := by
    exact MallocngMappedDelta.mono (by omega) (allocSlotPlacedByteBound_root_add hlenG)
      (MallocngMappedDelta.trans hDelta hMap.2.2.2.2.2.2.2.2.2.2.1)
  refine ⟨MallocngProcPreserved.trans hProc hMap.2.2.2.2.2.1, rfl, hRel.1,
    hEff.trans hRel.2.1, hCount.trans hRel.2.2.1, hRel.2.2.2,
    ?_, by simp only [State.readReg32, h0]; rfl, by omega,
    ⟨g, List.Mem.head _, by simpa only [next, rawSlotRootState, List.length_set] using hscA,
      show 0 < (newGroupSlots (cnt - 1) _).length by simp [newGroupSlots], rfl,
      ?_, by simp [next, rawSlotRootState, g, rawSlotRootGroup], rfl, fun _ => hZero⟩,
    hOrph, hd, ?_⟩
  · intro k hk hk1 hk0
    dsimp only [rawSlotRootState] at hk1 ⊢
    rw [List.getElem_set_ne (by omega : sc ≠ k)]
    exact hActLow k hk (by simpa using hk1) hk0
  · dsimp only [g, rawSlotRootGroup, GroupDesc.stride]
    exact root_stride_ge_req hsc hReq hMapPos (fun hl0 => by rw [hmp]; exact hRq (by omega))
  · intro hCl U hUle hU
    exact (hGroups hCl U hUle hU).cons fun _ _ => by
      change len / 4096 * 4096 ≤ Cost.grpMax sc U
      rw [hmp]
      exact Nat.le_trans hRB (Cost.rootBytesAt_le_grpMax sc (Nat.le_trans (hUse hCl) hUle))

end CaseStudies.AlloyRlp.Proofs.Raw
