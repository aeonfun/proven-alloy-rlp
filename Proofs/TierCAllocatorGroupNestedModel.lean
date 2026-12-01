module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedZero
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The real nested group: its storage belongs to the claimed parent slot. -/
def tierCNestedGroup (m mb : BitVec 64) (sc lastIdx : Nat) (pg : GroupDesc)
    (actB : BitVec 8) : GroupDesc :=
  let activeIdx := (actB &&& 0x1f#8).toNat
  let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
  { metaPtr := m, prev := m, next := m, mem := mb,
    availMask := initAvail - 1#32,
    freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail,
    lastIdx := lastIdx, sc := sc, maplen := 0, activeByte := actB,
    parentMeta := some pg.metaPtr, nestedCap := slotStride pg.sc - 4,
    slots := newGroupSlots lastIdx activeIdx, freshZero := false }

/-- Consume one pending metadata record and the actual claimed parent slot. -/
def tierCNestedGroupSt (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx pIdx : Nat) (pg : GroupDesc) (actB : BitVec 8)
    (slotBs : List (BitVec 8)) : MallocngSt :=
  let cg := tierCNestedGroup m mb sc lastIdx pg actB
  { st with
    ctx := { st.ctx with
      active := st.ctx.active.set sc m,
      usageByClass := st.ctx.usageByClass.set sc
        (st.ctx.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cg.cnt) }
    reservedMetas := st.reservedMetas.tail
    groups := cg :: st.groups.map (fun g => if g.metaPtr == pg.metaPtr then
      { pg with slots := pg.slots.set pIdx (.liveNested m) } else g)
    activeLists := st.activeLists.set sc [m]
    masterDom := extendDom st.masterDom m 40
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal
      (pg.slotStart pIdx - 4#64) slotBs) m cg.metaBytes }

/-- Reassemble concrete ownership after the actual nested stores/publication.
The pending metadata and claimed parent determine the successor, and all live
user accounting is unchanged. No additional mapping is introduced. -/
theorem tierCNestedGroupSt_bundle {inflight : Nat} {A : VerifiedLibraries.Mallocng.MallocngAddrs} {γ : GhostName}
    {brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight (inflight + 1) A.base brkStart brk liveCost peakCost st)
    {sc : Nat} (hsc48 : sc < 48) (hscA : sc < st.ctx.active.length)
    (hscL : sc < st.activeLists.length) (hscU : sc < st.ctx.usageByClass.length)
    (hActZero : st.ctx.active[sc]'hscA = 0#64)
    {m : BitVec 64} (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    {pg : GroupDesc} (hpg : pg ∈ st.groups) {pIdx : Nat} (hpIdx : pIdx < pg.slots.length)
    (hClaimed : pg.slots[pIdx]'hpIdx = .claimed) (hpSc24 : pg.sc ≤ 24) (hscLtPg : sc < pg.sc)
    {mb : BitVec 64} {lastIdx : Nat} {actB : BitVec 8}
    (hLastGe1 : 1 ≤ lastIdx) (hLast31 : lastIdx ≤ 31)
    (hActLe : (actB &&& 0x1f#8).toNat ≤ lastIdx) (hActPos : (actB &&& 0x1f#8).toNat < lastIdx → 0 < sc)
    (hMbLoStart : (pg.slotStart pIdx).toNat ≤ mb.toNat)
    (hMbAlign : (mb.toNat - (pg.slotStart pIdx).toNat) % 16 = 0)
    (hMbEnd : mb.toNat + (slotStride pg.sc - 4) ≤ (pg.slotEnd pIdx).toNat)
    (hOffUnits : (mb.toNat - pg.storage.toNat) / 16 ≤ 65535)
    (hCapLe : 12 + (lastIdx + 1) * slotStride sc ≤ slotStride pg.sc - 4)
    {slotBs' : List (BitVec 8)} (hSlotBsLen : slotBs'.length = pg.stride + 1)
    (hVStart : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs' (pg.slotStart pIdx - 4#64) = 0#8)
    (hVEnd : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs' (pg.slotEnd pIdx) = 0#8)
    (hVMb4 : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs' (mb - 4#64) = 0#8)
    (hVMb3 : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs' (mb - 3#64) =
      BitVec.ofNat 8 ((6 <<< 5) ||| pIdx))
    (hVMb2 : readBytesFromMap (writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs') (mb - 2#64) 2 =
      unpack16 (BitVec.ofNat 16 ((mb.toNat - pg.storage.toNat) / 16)))
    (hVMb0 : readBytesFromMap (writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs') mb 8 = unpack64 m)
    (hVMb8 : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs' (mb + 8#64) = actB)
    (hVCgEnd : writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs'
      (mb + BitVec.ofNat 64 (12 + (lastIdx + 1) * slotStride sc)) = 0#8)
    (hVCgHdr : ∀ idx : Nat, idx < lastIdx + 1 →
      writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs'
        (mb + BitVec.ofNat 64 (12 + idx * slotStride sc)) = 0#8) :
    let after := tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB slotBs'
    let cg := tierCNestedGroup m mb sc lastIdx pg actB
    MallocngWFInflight inflight A.base brkStart brk liveCost peakCost after ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
    after.liveMap = st.liveMap ∧ after.metaAreas = st.metaAreas ∧
    cg ∈ after.groups ∧ 0 < cg.slots.length ∧
    cg.slots[0]'(by simp [cg, tierCNestedGroup, newGroupSlots]) = .claimed ∧
    cg.isMmapped = false ∧
    (MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ after.ctx.toBytes) ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      (m ↦ₛ cg.metaBytes) ∗ ((pg.slotStart pIdx - 4#64) ↦ₛ slotBs') ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧
        ¬ InRegion (pg.slotStart pIdx - 4#64) (pg.stride + 1) a) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ⊢
        MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost after) := by
  dsimp only
  have hget : st.ctx.usageByClass.getD sc 0#64 = st.ctx.usageByClass[sc]'hscU :=
    by simp [List.getD, List.getElem?_eq_getElem hscU]
  obtain ⟨hw, hcost, hcount, hnot, hbm, hpn, hmp⟩ :=
    wf_alloc_nested hwf hsc48 hscA hscL hscU hActZero hRes hpg hpIdx hClaimed
      hpSc24 hscLtPg hLastGe1 hLast31 hActLe hActPos hMbLoStart hMbAlign hMbEnd
      hOffUnits hCapLe hSlotBsLen hVStart hVEnd hVMb4 hVMb3 hVMb2 hVMb0 hVMb8 hVCgEnd hVCgHdr
  have hw' : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost
      (tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB slotBs') := by
    simpa only [tierCNestedGroupSt, tierCNestedGroup, hget] using hw
  refine ⟨hw', ?_, ?_, rfl, rfl, List.mem_cons_self,
    by simp [tierCNestedGroup, newGroupSlots], rfl,
    by simpa only [tierCNestedGroup] using hnot, ?_⟩
  · simpa only [tierCNestedGroupSt, tierCNestedGroup, hget] using hcost
  · simpa only [tierCNestedGroupSt, tierCNestedGroup, hget] using hcount
  · rw [coreSt_eq_parts hw']
    let after := tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB slotBs'
    let cg := tierCNestedGroup m mb sc lastIdx pg actB
    have hb : ((m ↦ₛ cg.metaBytes) ∗ ((pg.slotStart pIdx - 4#64) ↦ₛ slotBs') ∗
        ByteMap st.masterDom (fun a => OwnedRwByte st a ∧
          ¬ InRegion (pg.slotStart pIdx - 4#64) (pg.stride + 1) a) st.byteVal) =
        ByteMap after.masterDom (OwnedRwByte after) after.byteVal := by
      simpa only [after, cg, tierCNestedGroupSt, tierCNestedGroup, hget] using hbm
    have hp : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
        ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal := by
      simpa only [after, tierCNestedGroupSt, tierCNestedGroup, hget] using hpn
    have hm : MappedSet st.masterDom (OwnedMappedByte st) =
        MappedSet after.masterDom (OwnedMappedByte after) := by
      simpa only [after, tierCNestedGroupSt, tierCNestedGroup, hget] using hmp
    rw [← hb, ← hp, ← hm]
    unfold MallocngCoreFixedA
    sep_entail

end CaseStudies.AlloyRlp.Proofs
