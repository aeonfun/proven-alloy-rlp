module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootAbsorb
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Descriptor installed by the actual nested publication block. -/
def rawSlotNestedGroup (m mb : BitVec 64) (sc lastIdx : Nat) (actB : BitVec 8)
    (pg : GroupDesc) : GroupDesc :=
  { rawSlotRootGroup m mb sc lastIdx 0 actB with
    parentMeta := some pg.metaPtr, nestedCap := slotStride pg.sc - 4, freshZero := false }

/-- Exact nested update: the claimed parent becomes a live nested slot;
its bytes and the reserved metadata descriptor are absorbed without a new map. -/
def rawSlotNestedState (st : MallocngSt) (m mb : BitVec 64) (sc lastIdx : Nat)
    (actB : BitVec 8) (pg : GroupDesc) (pIdx : Nat) (slotBs : List (BitVec 8))
    (tail : List (BitVec 64)) (hscU : sc < st.ctx.usageByClass.length) : MallocngSt :=
  let g := rawSlotNestedGroup m mb sc lastIdx actB pg
  { st with
    ctx := { st.ctx with active := st.ctx.active.set sc m, usageByClass := st.ctx.usageByClass.set sc (st.ctx.usageByClass[sc]'hscU + BitVec.ofNat 64 g.cnt) },
    reservedMetas := tail,
    groups := g :: st.groups.map (fun old => if old.metaPtr == pg.metaPtr then
      { pg with slots := pg.slots.set pIdx (.liveNested m) } else old),
    activeLists := st.activeLists.set sc [m], masterDom := extendDom st.masterDom m 40,
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal (pg.slotStart pIdx - 4#64) slotBs) m g.metaBytes }

/-- The original reviewed allocator invariant reseals the actual nested
bytes. The old PROT_NONE ownership and mapping tokens are exactly preserved. -/
theorem raw_slot_nested_model {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight (inflight + 1) base brkStart brk liveCost peakCost st)
    {sc : Nat} (hsc48 : sc < 48) (hscA : sc < st.ctx.active.length)
    (hscL : sc < st.activeLists.length) (hscU : sc < st.ctx.usageByClass.length)
    (hActZero : st.ctx.active[sc]'hscA = 0#64)
    {m : BitVec 64} {resTail : List (BitVec 64)} (hRes : st.reservedMetas = m :: resTail)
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
    let g := rawSlotNestedGroup m mb sc lastIdx actB pg
    let next := rawSlotNestedState st m mb sc lastIdx actB pg pIdx slotBs' resTail hscU
    MallocngWFInflight inflight base brkStart brk liveCost peakCost next ∧
    totalLiveEffCost next = totalLiveEffCost st ∧ totalLiveCount next = totalLiveCount st ∧
    g.isMmapped = false ∧
    ((m ↦ₛ g.metaBytes) ∗ ((pg.slotStart pIdx - 4#64) ↦ₛ slotBs') ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧
        ¬ InRegion (pg.slotStart pIdx - 4#64) (pg.stride + 1) a) st.byteVal) =
      ByteMap next.masterDom (OwnedRwByte next) next.byteVal ∧
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
      ProtNoneByteMap next.masterDom (OwnedProtNoneByte next) next.byteVal ∧
    MappedSet st.masterDom (OwnedMappedByte st) = MappedSet next.masterDom (OwnedMappedByte next) := by
  exact wf_alloc_nested hwf hsc48 hscA hscL hscU hActZero hRes hpg hpIdx hClaimed hpSc24 hscLtPg
    hLastGe1 hLast31 hActLe hActPos hMbLoStart hMbAlign hMbEnd hOffUnits hCapLe
    hSlotBsLen hVStart hVEnd hVMb4 hVMb3 hVMb2 hVMb0 hVMb8 hVCgEnd hVCgHdr

/-- Nested construction changes no dynamic mapping roots. -/
theorem raw_slot_nested_roots {st : MallocngSt} {m mb : BitVec 64} {sc lastIdx : Nat}
    {actB : BitVec 8} {pg : GroupDesc} {pIdx : Nat} {slotBs : List (BitVec 8)}
    {tail : List (BitVec 64)} {hscU : sc < st.ctx.usageByClass.length}
    (hnodup : (st.groups.map GroupDesc.metaPtr).Nodup) (hpg : pg ∈ st.groups) :
    dynamicRootRegions (rawSlotNestedState st m mb sc lastIdx actB pg pIdx slotBs tail hscU) =
      dynamicRootRegions st := by
  dsimp only [rawSlotNestedState, rawSlotNestedGroup, rawSlotRootGroup, dynamicRootRegions]
  rw [List.filter_cons_of_neg (by simp), groups_set_claimed_roots st.groups hnodup hpg pIdx m]

end CaseStudies.AlloyRlp.Proofs.Raw
