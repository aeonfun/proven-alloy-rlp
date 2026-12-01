module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootMap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Root descriptor written by the actual publication block. -/
def rawSlotRootGroup (m mb : BitVec 64) (sc lastIdx maplen : Nat) (actB : BitVec 8) : GroupDesc :=
  let activeIdx := (actB &&& 0x1f#8).toNat
  let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
  { metaPtr := m, prev := m, next := m, mem := mb,
    availMask := initAvail - 1#32,
    freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail,
    lastIdx := lastIdx, sc := sc, maplen := maplen, activeByte := actB,
    parentMeta := none, nestedCap := 0,
    slots := newGroupSlots lastIdx activeIdx, freshZero := true }

/-- Exact model update after root publication. The old reserved metadata
head becomes the descriptor; its entire fresh mapping becomes a root. -/
def rawSlotRootState (st : MallocngSt) (m mb : BitVec 64) (sc lastIdx maplen : Nat)
    (actB : BitVec 8) (mmapCtr : BitVec 32) (unmap bounces : List (BitVec 8)) (seq : BitVec 8)
    (tail : List (BitVec 64)) (hscU : sc < st.ctx.usageByClass.length) : MallocngSt :=
  let g := rawSlotRootGroup m mb sc lastIdx maplen actB
  let bs := unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8
  { st with
    ctx := { st.ctx with mmapCounter := mmapCtr, active := st.ctx.active.set sc m, usageByClass := st.ctx.usageByClass.set sc (st.ctx.usageByClass[sc]'hscU + BitVec.ofNat 64 g.cnt), unmapSeq := unmap, bounces := bounces, seq := seq },
    reservedMetas := tail, groups := g :: st.groups, activeLists := st.activeLists.set sc [m],
    masterDom := extendDom (extendDom st.masterDom m 40) mb (maplen * 4096),
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal mb bs) m g.metaBytes }

/-- Full-core absorption of the actual published root bytes. Every spatial
resource is retained: old authority, auxiliary state, RW/prot-none maps,
old mapping tokens, the new descriptor and its full mmap reservation. -/
theorem raw_slot_root_absorb (inflight liveCost peakCost : Nat) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (brkStart brk : BitVec 64) (st : MallocngSt)
    (m mb : BitVec 64) (sc lastIdx maplen : Nat) (actB : BitVec 8)
    (mmapCtr : BitVec 32) (unmap bounces : List (BitVec 8)) (seq : BitVec 8) (tail : List (BitVec 64))
    (hwf : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st)
    (hsc : sc < 48) (hscA : sc < st.ctx.active.length) (hscL : sc < st.activeLists.length)
    (hscU : sc < st.ctx.usageByClass.length) (hAct : st.ctx.active[sc]'hscA = 0#64)
    (hRes : st.reservedMetas = m :: tail) (hMapPos : 0 < maplen)
    (hMbLo : 4096 ≤ mb.toNat) (hMbAl : mb.toNat % 4096 = 0)
    (hMbHi : mb.toNat + maplen * 4096 ≤ 2^48)
    (hSc25 : sc ≤ 25 → maplen * 4096 ≤ 65536) (hSc48M : maplen * 4096 ≤ 1048576)
    (hLast0 : lastIdx = 0 → maplen * 4096 - 16 ≤ slotStride sc ∨
      (24 ≤ sc ∧ maplen * 4096 = pageAlignUp (slotStride sc + 16)))
    (hLast31 : lastIdx ≤ 31) (hActLe : (actB &&& 0x1f#8).toNat ≤ lastIdx)
    (hActPos : (actB &&& 0x1f#8).toNat < lastIdx → 0 < sc)
    (hCapLt : 12 + (lastIdx + 1) *
      (if lastIdx == 0 && 0 < maplen then maplen * 4096 - 16 else slotStride sc) < maplen * 4096)
    (hDisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions mb (maplen * 4096) r.1 r.2)
    (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150) :
    let g := rawSlotRootGroup m mb sc lastIdx maplen actB
    let next := rawSlotRootState st m mb sc lastIdx maplen actB mmapCtr unmap bounces seq tail hscU
    MallocngWFInflight inflight A.base brkStart brk liveCost peakCost next ∧
    totalLiveEffCost next = totalLiveEffCost st ∧ totalLiveCount next = totalLiveCount st ∧
    (∀ a, InRegion (g.slotStart 0) g.stride a → next.byteVal a = 0#8) ∧
    (((A.ctx ↦ₛ next.ctx.toBytes) ∗ rawMallocSeqCoreRest γ A st ∗
      (m ↦ₛ g.metaBytes) ∗
      (mb ↦ₛ (unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8)) ∗
      memMapped mb (maplen * 4096)) ⊢
      MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost next) := by
  intro g next
  obtain ⟨hwfNext, hCost, hCount, hRw, hNone, hMapped, hZero⟩ :=
    wf_alloc_root_mmap (mmapCtr' := mmapCtr) (unmapSeq' := unmap) (bounces' := bounces) (seq' := seq)
      hwf hsc hscA hscL hscU hAct hRes hMapPos hMbLo hMbAl hMbHi hSc25 hSc48M hLast0
      hLast31 hActLe hActPos hCapLt hDisj hUnmap hBounces hBnc
  change MallocngWFInflight inflight A.base brkStart brk liveCost peakCost next at hwfNext
  change totalLiveEffCost next = totalLiveEffCost st at hCost
  change totalLiveCount next = totalLiveCount st at hCount
  change ∀ a, InRegion (g.slotStart 0) g.stride a → next.byteVal a = 0#8 at hZero
  change ((m ↦ₛ g.metaBytes) ∗
    (mb ↦ₛ (unpack64 m ++ [actB] ++ List.replicate (maplen * 4096 - 9) 0#8)) ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal) =
    ByteMap next.masterDom (OwnedRwByte next) next.byteVal at hRw
  change ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
    ProtNoneByteMap next.masterDom (OwnedProtNoneByte next) next.byteVal at hNone
  change (memMapped mb (maplen * 4096) ∗ MappedSet st.masterDom (OwnedMappedByte st)) =
    MappedSet next.masterDom (OwnedMappedByte next) at hMapped
  refine ⟨hwfNext, hCost, hCount, hZero, ?_⟩
  rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwfNext]
  unfold rawMallocSeqCoreRest rawMetaCoreRest
  rw [← hRw, ← hNone, ← hMapped]
  apply Entails.of_eq
  dsimp only [next, rawSlotRootState]
  ac_rfl

/-- Old roots and the pending map survive absorption into the new model. -/
theorem raw_slot_root_roots (st : MallocngSt) (m mb : BitVec 64) (sc lastIdx maplen : Nat)
    (actB : BitVec 8) (mmapCtr : BitVec 32) (unmap bounces : List (BitVec 8)) (seq : BitVec 8)
    (tail : List (BitVec 64)) (hscU : sc < st.ctx.usageByClass.length) (hMapPos : 0 < maplen) :
    ∀ r ∈ dynamicRootRegions st ++ [(mb, maplen * 4096)],
      r ∈ dynamicRootRegions (rawSlotRootState st m mb sc lastIdx maplen actB mmapCtr unmap bounces seq tail hscU) := by
  intro r hr
  simp only [dynamicRootRegions, rawSlotRootState, rawSlotRootGroup, List.filter_cons,
    decide_eq_true hMapPos, ite_true, List.map_cons]
  rcases List.mem_append.mp hr with hold | hnew
  · unfold dynamicRootRegions at hold
    rcases List.mem_append.mp hold with hstatic | hgroup
    · exact List.mem_append_left _ hstatic
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hgroup)
  · have he : r = (mb, maplen * 4096) := by simpa using hnew
    subst r
    exact List.mem_append_right _ List.mem_cons_self

end CaseStudies.AlloyRlp.Proofs.Raw
