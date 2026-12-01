module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootMapCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Concrete root group after publication and the initial slot claim. -/
def tierCRootGroup (m mb : BitVec 64) (sc lastIdx maplen : Nat) (actB : BitVec 8) : GroupDesc :=
  let activeIdx := (actB &&& 0x1f#8).toNat
  let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
  { metaPtr := m, prev := m, next := m, mem := mb,
    availMask := initAvail - 1#32,
    freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail,
    lastIdx := lastIdx, sc := sc, maplen := maplen, activeByte := actB,
    parentMeta := none, nestedCap := 0,
    slots := newGroupSlots lastIdx activeIdx, freshZero := true }

/-- Exact concrete heap after consuming the returned pending metadata slot. -/
def tierCRootGroupSt (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx maplen : Nat) (actB : BitVec 8) : MallocngSt :=
  let cg := tierCRootGroup m mb sc lastIdx maplen actB
  let grpBs := unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8
  { st with
    ctx := { st.ctx with
      mmapCounter := st.ctx.mmapCounter + 1#32,
      active := st.ctx.active.set sc m,
      usageByClass := st.ctx.usageByClass.set sc
        (st.ctx.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cg.cnt) }
    reservedMetas := st.reservedMetas.tail
    groups := cg :: st.groups
    activeLists := st.activeLists.set sc [m]
    masterDom := extendDom (extendDom st.masterDom m 40) mb (maplen * 4096)
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal mb grpBs) m cg.metaBytes }

/-- Pure ownership absorption of the real root mapping. The pending slot,
actual geometry and freshness determine the successor; live user accounting
is unchanged and slot zero is claimed with genuinely zero initialized bytes. -/
theorem tierCRootGroupSt_bundle
    {inflight : Nat} {A : VerifiedLibraries.Mallocng.MallocngAddrs}
    {γ : GhostName} {brkStart brk m mb : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt} {sc lastIdx maplen : Nat} {actB : BitVec 8}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st)
    (hsc : sc < 48) (hscPos : 0 < sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hMapPos : 0 < maplen) (hMbLo : 4096 ≤ mb.toNat)
    (hMbAl : mb.toNat % 4096 = 0) (hMbHi : mb.toNat + maplen * 4096 ≤ 2^48)
    (hSc25 : sc ≤ 25 → maplen * 4096 ≤ 65536) (hSc48M : maplen * 4096 ≤ 1048576)
    (hLast0 : lastIdx = 0 → maplen * 4096 - 16 ≤ slotStride sc ∨
      (24 ≤ sc ∧ maplen * 4096 = pageAlignUp (slotStride sc + 16)))
    (hLast31 : lastIdx ≤ 31) (hActLe : (actB &&& 0x1f#8).toNat ≤ lastIdx)
    (hCap : 12 + (lastIdx + 1) *
      (if lastIdx == 0 && 0 < maplen then maplen * 4096 - 16 else slotStride sc) < maplen * 4096)
    (hDisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions mb (maplen * 4096) r.1 r.2) :
    let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
    let cg := tierCRootGroup m mb sc lastIdx maplen actB
    MallocngWFInflight inflight A.base brkStart brk liveCost peakCost after ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
    after.liveMap = st.liveMap ∧ after.metaAreas = st.metaAreas ∧
    cg ∈ after.groups ∧ 0 < cg.slots.length ∧ cg.slots[0]'(by simp [cg, tierCRootGroup, newGroupSlots]) = .claimed ∧
    (∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
    (MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ after.ctx.toBytes) ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      (m ↦ₛ cg.metaBytes) ∗
      (mb ↦ₛ (unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8)) ∗
      memMapped mb (maplen * 4096) ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ⊢
        MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost after) := by
  dsimp only
  have ha : sc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc
  have hu : sc < st.ctx.usageByClass.length := by rw [hw.ctx_lens.2.1]; exact hsc
  have hl : sc < st.activeLists.length := by rw [hw.ctx_lens.2.2.2.2.2]; exact hsc
  have hget : st.ctx.usageByClass.getD sc 0#64 = st.ctx.usageByClass[sc]'hu :=
    by simp [List.getD, List.getElem?_eq_getElem hu]
  obtain ⟨hwf, hcost, hcount, hbm, hpn, hmp, hzero⟩ :=
    wf_alloc_root_mmap (mmapCtr' := st.ctx.mmapCounter + 1#32)
      (unmapSeq' := st.ctx.unmapSeq) (bounces' := st.ctx.bounces) (seq' := st.ctx.seq)
      hw hsc ha hl hu (hAct0 ha) hRes hMapPos hMbLo hMbAl hMbHi hSc25 hSc48M
      hLast0 hLast31 hActLe (fun _ => hscPos) hCap hDisj
      hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 hw.bounces_wf
  have hwf' : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost
      (tierCRootGroupSt st m mb sc lastIdx maplen actB) := by
    simpa only [tierCRootGroupSt, tierCRootGroup, hget] using hwf
  refine ⟨hwf', ?_, ?_, rfl, rfl, List.mem_cons_self, by simp [tierCRootGroup, newGroupSlots],
    rfl, ?_, ?_⟩
  · simpa only [tierCRootGroupSt, tierCRootGroup, hget] using hcost
  · simpa only [tierCRootGroupSt, tierCRootGroup, hget] using hcount
  · simpa only [tierCRootGroupSt, tierCRootGroup, hget] using hzero
  · rw [coreSt_eq_parts hwf']
    let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
    let cg := tierCRootGroup m mb sc lastIdx maplen actB
    have hb : ((m ↦ₛ cg.metaBytes) ∗
        (mb ↦ₛ (unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8)) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal) =
        ByteMap after.masterDom (OwnedRwByte after) after.byteVal := by
      simpa only [after, cg, tierCRootGroupSt, tierCRootGroup, hget] using hbm
    have hp : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
        ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal := by
      simpa only [after, tierCRootGroupSt, tierCRootGroup, hget] using hpn
    have hm : (memMapped mb (maplen * 4096) ∗ MappedSet st.masterDom (OwnedMappedByte st)) =
        MappedSet after.masterDom (OwnedMappedByte after) := by
      simpa only [after, tierCRootGroupSt, tierCRootGroup, hget] using hmp
    rw [← hb, ← hp, ← hm]
    unfold MallocngCoreFixedA
    sep_entail

end CaseStudies.AlloyRlp.Proofs
