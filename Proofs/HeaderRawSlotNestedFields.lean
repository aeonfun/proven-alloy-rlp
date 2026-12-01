module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Every alloc_slot caller field follows from the exact actual nested
state and the preceding metadata/parent-call history. The suffix introduces
no new mapping, live allocation or additional allocator assumption. -/
theorem raw_slot_nested_full_fields
    {entry parent sf : State} {st0 st : MallocngSt} {m mb : BitVec 64}
    {sc req cnt peakCount : Nat} {actB : BitVec 8} {pg : GroupDesc} {pIdx : Nat}
    {slotBs : List (BitVec 8)} (hscU : sc < st.ctx.usageByClass.length)
    (hscA : sc < st.ctx.active.length) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hcnt : 2 ≤ cnt) (hcnt32 : cnt ≤ 32) (hActB : (actB &&& 0x1f#8).toNat = cnt - 1)
    (hnodup : (st.groups.map GroupDesc.metaPtr).Nodup) (hpg : pg ∈ st.groups)
    (hRel : st.liveMap = st0.liveMap ∧ totalLiveEffCost st = totalLiveEffCost st0 ∧
      totalLiveCount st = totalLiveCount st0 ∧
      st.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101))
    (hActLow : ∀ k, k < sc → ∀ hk1 : k < st.ctx.active.length,
      ∀ hk0 : k < st0.ctx.active.length, st.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0)
    (hNo : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st) entry.mem parent.mem)
    (hDelta : MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1))
      (allocSlotPlacedByteBound sc peakCount) entry.mem parent.mem)
    (hGroups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
      Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st.groups)
    (hProc : MallocngProcPreserved entry parent) (hp : RawSlotPureStatePres parent sf)
    (h0 : sf.readReg64 .x0 = 0#64)
    (hEff : totalLiveEffCost (rawSlotNestedState st m mb sc (cnt - 1) actB pg pIdx slotBs
      st0.reservedMetas hscU) = totalLiveEffCost st)
    (hCount : totalLiveCount (rawSlotNestedState st m mb sc (cnt - 1) actB pg pIdx slotBs
      st0.reservedMetas hscU) = totalLiveCount st) :
    RawSlotFullFields sc req peakCount st0
      (rawSlotNestedState st m mb sc (cnt - 1) actB pg pIdx slotBs st0.reservedMetas hscU) entry sf 0 := by
  let next := rawSlotNestedState st m mb sc (cnt - 1) actB pg pIdx slotBs st0.reservedMetas hscU
  let g := rawSlotNestedGroup m mb sc (cnt - 1) actB pg
  have hRoots : dynamicRootRegions next = dynamicRootRegions st := raw_slot_nested_roots hnodup hpg
  have hSlot0 : (newGroupSlots (cnt - 1) (actB &&& 0x1f#8).toNat)[0]'(by simp [newGroupSlots]) = .claimed := by
    rfl
  refine ⟨MallocngProcPreserved.trans hProc hp.1.1, rfl, hRel.1,
    hEff.trans hRel.2.1, hCount.trans hRel.2.2.1, hRel.2.2.2,
    ?_, by simp only [State.readReg32, h0]; rfl, by omega,
    ⟨g, List.Mem.head _, by simpa only [next, rawSlotNestedState, List.length_set] using hscA,
      show 0 < (newGroupSlots (cnt - 1) _).length by simp [newGroupSlots], rfl,
      ?_, by simp [next, rawSlotNestedState, g, rawSlotNestedGroup, rawSlotRootGroup], hSlot0,
      fun hm => by simp [g, rawSlotNestedGroup, rawSlotRootGroup, GroupDesc.isMmapped] at hm; omega⟩,
    ?_, mappedDelta_perm_right hDelta hp.2.2, ?_⟩
  · intro k hk hk1 hk0
    dsimp only [rawSlotNestedState] at hk1 ⊢
    rw [List.getElem_set_ne (by omega : sc ≠ k)]
    exact hActLow k hk (by simpa using hk1) hk0
  · have hStrLo := (slotStride_bounds_48 hsc).1
    simpa only [g, rawSlotNestedGroup, rawSlotRootGroup, GroupDesc.stride,
      show cnt - 1 ≠ 0 by omega, beq_eq_false_iff_ne.mpr (by omega : cnt - 1 ≠ 0),
      Bool.false_and, Bool.false_eq_true, ite_false] using (show req + 4 ≤ slotStride sc by
        change req ≤ slotStride sc - 4 at hReq
        omega)
  · intro a hm hs
    rw [hRoots]
    exact hNo a (by simpa only [hp.2.2] using hm) hs
  · intro hCl U hUle hU
    have hb := hGroups hCl U hUle hU
    exact (hb.map_ite pg.metaPtr (g1 := { pg with slots := pg.slots.set pIdx (.liveNested m) })
      (hb pg hpg)).cons fun hpos _ => by
        change 0 < 0 at hpos
        omega

/-- The actual nested suffix preserves both physical charge and all prior
RW history, including history anchored before a preceding decoder malloc. -/
theorem raw_slot_nested_accounting {initial parent sf : State}
    {st : MallocngSt} {m mb : BitVec 64} {sc lastIdx : Nat} {actB : BitVec 8}
    {pg : GroupDesc} {pIdx : Nat} {slotBs : List (BitVec 8)} {tail : List (BitVec 64)}
    {hscU : sc < st.ctx.usageByClass.length}
    (hnodup : (st.groups.map GroupDesc.metaPtr).Nodup) (hpg : pg ∈ st.groups)
    (hp : RawSlotPureStatePres parent sf)
    (hc : HeapRwCover initial.mem parent.mem (dynamicRootRegions st)) :
    physPlusRw sf = physPlusRw parent ∧ rwBytes sf.mem = rwBytes parent.mem ∧
    sf.physMemAvail = parent.physMemAvail ∧
    HeapRwCover initial.mem sf.mem (dynamicRootRegions
      (rawSlotNestedState st m mb sc lastIdx actB pg pIdx slotBs tail hscU)) := by
  have hrw := rwBytes_congr (fun a => congrFun hp.2.2 a)
  refine ⟨by simp only [physPlusRw, hrw, hp.2.1], hrw, hp.2.1, ?_⟩
  rw [raw_slot_nested_roots hnodup hpg]
  simpa only [HeapRwCover, hp.2.2] using hc

end CaseStudies.AlloyRlp.Proofs.Raw
