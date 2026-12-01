/-
Copyright 2026 Google LLC

Model definitions copied from VerifiedLibraries/Mallocng/Proofs/Common.lean (Apache-2.0).
-/

module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib
public import CaseStudies.AlloyRlp.Spec.AllocatorModel.CostGroupTable

set_option autoImplicit false

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
open AllocatorPrimitives

def allMetaSlots (st : MallocngSt) : List (BitVec 64) :=
  st.metaAreas.flatMap fun ma => (List.range 101).map ma.slotAddr

def slotEffCost : SlotState → Nat
  | .liveUser _ _ effCost => effCost
  | _ => 0

def SlotState.isFree : SlotState → Bool
  | .freeAvail | .freeInactive => true
  | _ => false

def SlotState.isClaimed : SlotState → Bool
  | .claimed => true
  | _ => false

def totalClaimedSlots (st : MallocngSt) : Nat :=
  (st.groups.map fun g => (g.slots.filter SlotState.isClaimed).length).sum

def GroupDesc.isEmpty (g : GroupDesc) : Bool :=
  g.slots.all SlotState.isFree

def totalLiveEffCost (st : MallocngSt) : Nat :=
  (st.groups.map fun g => (g.slots.map slotEffCost).sum).sum

def slotLiveCount : SlotState → Nat
  | .liveUser _ _ _ => 1
  | _ => 0

def totalLiveCount (st : MallocngSt) : Nat :=
  (st.groups.map fun g => (g.slots.map slotLiveCount).sum).sum

def PairwiseDisjointRegions : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (b, n) :: rest =>
    (∀ x ∈ rest, DisjointRegions b n x.1 x.2) ∧ PairwiseDisjointRegions rest

def dynamicRootRegions (st : MallocngSt) : List (BitVec 64 × Nat) :=
  st.metaAreas.map (fun ma => (ma.base, 4096)) ++
  st.guardPages.map (fun gp => (gp, 4096)) ++
  st.availMetaPages.map (fun ap => (ap, 4096)) ++
  (st.groups.filter fun g => decide (0 < g.maplen)).map (fun g => (g.mem, g.maplen * 4096))

def MallocngCountIvsWF (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (st : MallocngSt) : Prop :=
  b.liveCount ≤ b.peakCount ∧
  totalLiveCount st ≤ b.liveCount ∧
  ivs = dynamicRootRegions st ∧
  ivs.length ≤ 48 + 2 * b.peakCount ∧
  st.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 ∧
  Cost.GroupsGrpBound (b.peakCount + 6) st.groups

/-- Well-formedness of slot `idx` inside `g` (`L3` bitmaps and in-band `IB = 4` headers/trailers). -/
def SlotWf (st : MallocngSt) (g : GroupDesc) (idx : Nat) (s : SlotState) : Prop :=
  let start := g.slotStart idx
  let slotEnd := g.slotEnd idx
  st.byteVal (start - 4#64) = 0#8 ∧
  (g.availMask.getLsbD idx = true ↔ s = .freeAvail) ∧
  (g.freedMask.getLsbD idx = true ↔ s = .freeInactive) ∧
  (g.activeIdx < idx → s = .freeInactive) ∧
  match s with
  | .freeAvail | .freeInactive | .claimed => True
  | .liveNested cm =>
    g.sc < 48 ∧
    ∃ cg ∈ st.groups,
      cg.metaPtr = cm ∧ cg.parentMeta = some g.metaPtr ∧
      start.toNat ≤ cg.mem.toNat ∧
      (cg.mem.toNat - start.toNat) % 16 = 0 ∧
      cg.mem.toNat + cg.nestedCap ≤ slotEnd.toNat ∧
      cg.nestedCap = slotStride g.sc - 4 ∧
      let totalOffUnits := (cg.mem.toNat - g.storage.toNat) / 16
      totalOffUnits ≤ 0xffff ∧
      st.byteVal (cg.mem - 4#64) = 0#8 ∧
      st.byteVal (cg.mem - 3#64) = BitVec.ofNat 8 ((6 <<< 5) ||| idx) ∧
      readBytesFromMap st.byteVal (cg.mem - 2#64) 2 =
        AllocatorPrimitives.unpack16 (BitVec.ofNat 16 totalOffUnits)
  | .liveUser userPtr reqSize effCost =>
    MallocngBlockWf userPtr reqSize ∧
    start.toNat ≤ userPtr.toNat ∧
    userPtr.toNat + reqSize ≤ slotEnd.toNat ∧
    let offBytes := userPtr.toNat - start.toNat
    let totalOffUnits := (userPtr.toNat - g.storage.toNat) / 16
    let reserved := slotEnd.toNat - (userPtr.toNat + reqSize)
    let r5 := min reserved 5
    max reqSize MallocngMinBlockCost ≤ effCost ∧
    (offBytes ≤ (effCost - max reqSize MallocngMinBlockCost) + 255 * 16 ∧
      effCost - max reqSize MallocngMinBlockCost ≤ MaxAlignedAllocAlign - 16 ∧
      effCost - max reqSize MallocngMinBlockCost ≤ st.liveMap.ov userPtr) ∧
    reserved < 2 ^ 31 ∧
    ((2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < effCost) ∧
      (g.sc < 48 → totalOffUnits < (idx + 1) * sizeClass g.sc)) ∧
    (g.sc = 63 → g.maplen * 4096 ≤ effCost + 8195) ∧
    st.byteVal (userPtr - 3#64) = BitVec.ofNat 8 ((r5 <<< 5) ||| idx) ∧
    (if totalOffUnits ≤ 0xffff then
       st.byteVal (userPtr - 4#64) = 0#8 ∧
       readBytesFromMap st.byteVal (userPtr - 2#64) 2 =
         AllocatorPrimitives.unpack16 (BitVec.ofNat 16 totalOffUnits)
     else
       g.sc = 63 ∧ idx = 0 ∧ totalOffUnits < 2 ^ 27 ∧
       st.byteVal (userPtr - 4#64) = 1#8 ∧
       readBytesFromMap st.byteVal (userPtr - 2#64) 2 = [0#8, 0#8] ∧
       readBytesFromMap st.byteVal (userPtr - 8#64) 4 =
         AllocatorPrimitives.unpack32 (BitVec.ofNat 32 totalOffUnits)) ∧
    (1 ≤ reserved → st.byteVal (userPtr + BitVec.ofNat 64 reqSize) = 0#8) ∧
    (5 ≤ reserved →
       st.byteVal (slotEnd - 5#64) = 0#8 ∧
       readBytesFromMap st.byteVal (slotEnd - 4#64) 4 =
         AllocatorPrimitives.unpack32 (BitVec.ofNat 32 reserved))

/-- Well-formedness of a single active `GroupDesc` (`L2` + `L3`). -/
def GroupWf (st : MallocngSt) (g : GroupDesc) : Prop :=
  (g.sc < 48 ∨ g.sc = 63) ∧
  g.lastIdx ≤ 31 ∧
  g.slots.length = g.cnt ∧
  (g.sc = 63 → g.lastIdx = 0 ∧ 0 < g.maplen ∧ g.prev = 0#64 ∧ g.next = 0#64) ∧
  4096 ≤ g.mem.toNat ∧
  g.mem.toNat % 16 = 0 ∧
  g.mem.toNat + g.totalBytes ≤ 2 ^ 48 ∧
  12 + g.cnt * g.stride ≤ g.totalBytes ∧
  (0 < g.maplen → 12 + g.cnt * g.stride < g.totalBytes) ∧
  st.byteVal (g.slotEnd g.lastIdx) = 0#8 ∧
  (0 < g.maplen ↔ g.parentMeta = none) ∧
  (0 < g.maplen →
    g.mem.toNat % 4096 = 0 ∧ g.nestedCap = 0 ∧
    (g.sc ≤ 25 → g.maplen * 4096 ≤ 65536) ∧
    (g.sc < 48 → g.maplen * 4096 ≤ 1048576 ∧
      (g.lastIdx = 0 → g.stride ≤ slotStride g.sc ∨
        (24 ≤ g.sc ∧ g.maplen * 4096 = pageAlignUp (slotStride g.sc + 16))))) ∧
  (g.maplen = 0 →
    1 ≤ g.lastIdx ∧
    ∃ pg ∈ st.groups, ∃ pIdx : Nat, ∃ hp : pIdx < pg.slots.length,
      g.parentMeta = some pg.metaPtr ∧
      pg.sc < 48 ∧ g.sc < pg.sc ∧
      pg.sc ≤ 24 ∧
      pg.slots[pIdx]'hp = .liveNested g.metaPtr ∧
      (pg.slotStart pIdx).toNat ≤ g.mem.toNat ∧
      g.mem.toNat + g.nestedCap ≤ (pg.slotEnd pIdx).toNat ∧
      g.nestedCap = slotStride pg.sc - 4) ∧
  g.availMask &&& g.freedMask = 0#32 ∧
  (g.availMask ||| g.freedMask).toNat < 2 ^ g.cnt ∧
  g.activeIdx ≤ g.lastIdx ∧
  readBytesFromMap st.byteVal g.metaPtr 40 = g.metaBytes ∧
  readBytesFromMap st.byteVal g.mem 8 = AllocatorPrimitives.unpack64 g.metaPtr ∧
  st.byteVal (g.mem + 8#64) = g.activeByte ∧
  ∀ idx : Nat, (hIdx : idx < g.slots.length) → SlotWf st g idx (g.slots[idx]'hIdx)

def findGroupByMeta (st : MallocngSt) (m : BitVec 64) : Option GroupDesc :=
  st.groups.find? (·.metaPtr == m)

/-- Well-formedness of `ctx.active[sc]` (`L4`) for size class `sc < 48`. -/
def ActiveClassWf (st : MallocngSt) (sc : Nat) (head : BitVec 64) (ms : List (BitVec 64)) : Prop :=
  (∀ m ∈ ms, ∃ g ∈ st.groups, g.metaPtr = m ∧ g.sc = sc) ∧
  CircularDllWf head
    (ms.filterMap fun m =>
      (findGroupByMeta st m).map fun g => (g.metaPtr, g.prev, g.next)) ∧
  (ms.filterMap fun m => (findGroupByMeta st m).map fun g => (g.metaPtr, g.prev, g.next)).length =
    ms.length ∧
  (∀ g ∈ st.groups, g.sc = sc →
    (g.metaPtr ∉ ms ↔ (g.prev = 0#64 ∧ g.next = 0#64)) ∧
    (g.metaPtr ∉ ms → g.availMask = 0#32 ∧ g.freedMask = 0#32 ∧ g.activeIdx = g.lastIdx)) ∧
  (∀ i : Nat, (hi : i < ms.length) → 0 < i →
    ∀ g ∈ st.groups, g.metaPtr = ms[i]'hi → g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
  (∀ g₁ ∈ st.groups, ∀ g₂ ∈ st.groups,
    g₁.sc = sc → g₂.sc = sc →
    g₁.activeIdx < g₁.lastIdx → g₂.activeIdx < g₂.lastIdx → g₁.metaPtr = g₂.metaPtr) ∧
  (∀ g ∈ st.groups, g.sc = sc → g.activeIdx < g.lastIdx → g.metaPtr ∈ ms ∧ 0 < sc)

/-- Machine-level heap invariant (`L0`-`L5` and virtual-memory accounting) for `mallocng` loaded at
    `base` with break segment `[brkStart, brk)`, cost counters `(liveCost, peakCost)`, and at most
    `inflight` carved-out `40`-byte `struct meta` slots (`inflight = 0` at API boundaries). -/
structure MallocngWFInflight (inflight : Nat) (base brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) : Prop where
  /-- `L0`: break segment alignment/bounds (`MallocngBrkStartWf brkStart`). -/
  base_wf : True
  brk_bounds :
    0x10000 ≤ brkStart.toNat ∧
    brkStart.toNat % 4096 = 0 ∧
    brk.toNat % 4096 = 0 ∧
    brkStart.toNat ≤ brk.toNat ∧
    brk.toNat ≤ 2 ^ 48
  /-- `L0`: fixed array lengths inside `struct malloc_context`. -/
  ctx_lens :
    st.ctx.active.length = 48 ∧
    st.ctx.usageByClass.length = 48 ∧
    st.ctx.unmapSeq.length = 32 ∧
    st.ctx.bounces.length = 32 ∧
    st.ctx.seqPad = List.replicate 7 0#8 ∧
    st.activeLists.length = 48
  /-- `L0`: `init_done ∈ {0, 1}`, and when `0` the entire dynamic state is empty. -/
  initDone_wf : st.ctx.initDone = 0#32 ∨ st.ctx.initDone = 1#32
  initZero_wf :
    st.ctx.initDone = 0#32 →
      st.ctx = { emptyCtxFields with seq := st.ctx.seq } ∧
      st.metaAreas = [] ∧ st.mmapMetaAreas = [] ∧
      st.guardPages = [] ∧ st.mmapGuardPages = [] ∧
      st.availMetaPages = [] ∧ st.freeMetas = [] ∧
      st.bumpMetas = [] ∧ st.reservedMetas = [] ∧
      st.groups = [] ∧ st.masterDom = [] ∧ brk = brkStart
  /-- `L0`: bounce counters capped at `150` and `usage_by_class[sc]` equals total slots in `sc`. -/
  bounces_wf : ∀ b ∈ st.ctx.bounces, b.toNat ≤ 150
  usage_wf :
    ∀ sc : Nat, (hsc : sc < st.ctx.usageByClass.length) →
      (st.ctx.usageByClass[sc]'hsc).toNat =
        ((st.groups.filter (·.sc == sc)).map GroupDesc.cnt).sum
  /-- `L0`/`L1`: `brk` state vs `mmap` fallback (`ctx.brk == -1`). -/
  brk_mode_wf :
    (st.ctx.initDone = 1#32 ∧ st.ctx.brk ≠ (-1#64) →
      st.ctx.brk = brk ∧
      brkStart.toNat + 8192 ≤ brk.toNat ∧
      st.ctx.availMetaAreaCount = 0#64 ∧
      st.ctx.metaAllocShift = 0#64 ∧
      st.availMetaPages = []) ∧
    st.mmapMetaAreas =
      (st.metaAreas.map (·.base)).filter (fun mb => !decide (InRegion brkStart (brk.toNat - brkStart.toNat) mb)) ∧
    st.mmapGuardPages =
      st.guardPages.filter (fun gp => !decide (InRegion brkStart (brk.toNat - brkStart.toNat) gp)) ∧
    (brkStart.toNat < brk.toNat →
      brkStart ∈ st.guardPages ∧
      ∀ k : Nat, 1 ≤ k → k < (brk.toNat - brkStart.toNat) / 4096 →
        ∃ ma ∈ st.metaAreas, ma.base = brkStart + BitVec.ofNat 64 (4096 * k))
  /-- `L1`: `meta_area` pages, chain links, headers (`check == secret`, `nslots == 101`),
      `avail_meta_areas`, `guardPages`, `freeMetas`, `bumpMetas`, `reservedMetas`, and exact
      `101`-slot partition. -/
  metaAreas_wf :
    (st.metaAreas.map (·.base)).Nodup ∧
    (∀ ma ∈ st.metaAreas,
      4096 ≤ ma.base.toNat ∧ ma.base.toNat % 4096 = 0 ∧ ma.base.toNat + 4096 ≤ 2 ^ 48 ∧
      readBytesFromMap st.byteVal ma.base 24 =
        AllocatorPrimitives.unpack64 st.ctx.secret ++ AllocatorPrimitives.unpack64 ma.next ++ AllocatorPrimitives.unpack32 101#32 ++ AllocatorPrimitives.unpack32 0#32) ∧
    (match st.metaAreas with
     | [] => st.ctx.metaAreaHead = 0#64 ∧ st.ctx.metaAreaTail = 0#64
     | hd :: _ =>
       st.ctx.metaAreaHead = hd.base ∧
       (∀ hne : st.metaAreas ≠ [],
         st.ctx.metaAreaTail = (st.metaAreas.getLast hne).base ∧
         (st.metaAreas.getLast hne).next = 0#64) ∧
       ∀ i : Nat, (hi : i + 1 < st.metaAreas.length) →
         (st.metaAreas[i]'(Nat.lt_of_succ_lt hi)).next = (st.metaAreas[i + 1]'hi).base)
  guard_avail_wf :
    st.guardPages.Nodup ∧
    (∀ gp ∈ st.guardPages, 4096 ≤ gp.toNat ∧ gp.toNat % 4096 = 0 ∧ gp.toNat + 4096 ≤ 2 ^ 48) ∧
    st.availMetaPages =
      (List.range st.ctx.availMetaAreaCount.toNat).map
        (fun i => st.ctx.availMetaAreas + BitVec.ofNat 64 (4096 * i)) ∧
    (∀ ap ∈ st.availMetaPages,
      4096 ≤ ap.toNat ∧ ap.toNat % 4096 = 0 ∧ ap.toNat + 4096 ≤ 2 ^ 48 ∧
      readBytesFromMap st.byteVal ap 4096 = List.replicate 4096 0#8)
  inflight_wf : st.reservedMetas.length + totalClaimedSlots st ≤ inflight
  free_bump_metas_wf :
    CircularDllWf st.ctx.freeMetaHead
      (st.freeMetas.map fun fm => (fm.ptr, fm.prev, fm.next)) ∧
    (∀ fm ∈ st.freeMetas, readBytesFromMap st.byteVal fm.ptr 40 = fm.toBytes) ∧
    ((st.ctx.availMetaCount = 0#64 ∧ st.bumpMetas = []) ∨
     (0 < st.ctx.availMetaCount.toNat ∧ st.ctx.availMetaCount.toNat ≤ 101 ∧
      ∃ hne : st.metaAreas ≠ [],
        let tail := st.metaAreas.getLast hne
        let k0 := 101 - st.ctx.availMetaCount.toNat
        st.ctx.availMeta = tail.slotAddr k0 ∧
        st.bumpMetas = (List.range st.ctx.availMetaCount.toNat).map (fun j => tail.slotAddr (k0 + j)))) ∧
    (∀ bm ∈ st.bumpMetas, readBytesFromMap st.byteVal bm 40 = List.replicate 40 0#8) ∧
    let usedAndFree :=
      st.groups.map (·.metaPtr) ++ st.freeMetas.map (·.ptr) ++ st.bumpMetas ++ st.reservedMetas
    usedAndFree.Nodup ∧
    (∀ m, m ∈ usedAndFree ↔ m ∈ allMetaSlots st)
  /-- `L2` and `L3`: active groups, nesting forest, and pairwise disjointness of root regions. -/
  groups_nodup : (st.groups.map (·.metaPtr)).Nodup ∧ (st.groups.map (·.mem)).Nodup
  groups_wf : ∀ g ∈ st.groups, GroupWf st g
  regions_disjoint :
    PairwiseDisjointRegions (dynamicRootRegions st) ∧ True
  /-- `L4`: `ctx.active[0..47]` circular DLLs. -/
  active_wf :
    ∀ sc : Nat, (h1 : sc < st.ctx.active.length) → (h2 : sc < st.activeLists.length) →
      ActiveClassWf st sc (st.ctx.active[sc]'h1) (st.activeLists[sc]'h2)
  /-- `L5`: ghost live map correspondence. -/
  liveMap_wf :
    ∀ (p : BitVec 64) (n : Nat),
      st.liveMap p = some n ↔
        ∃ g ∈ st.groups, ∃ idx : Nat, ∃ hIdx : idx < g.slots.length, ∃ effCost : Nat,
          g.slots[idx]'hIdx = .liveUser p n effCost
  /-- `L5` and accounting: cost monotonicity, `effCost` sum, structural page/empty-group bounds, and
      `masterDom` coverage within `dynamicRootRegions`. -/
  live_le_peak : liveCost ≤ peakCost
  effCost_le_live : totalLiveEffCost st ≤ liveCost
  meta_pages_bound :
    st.metaAreas.length ≤ 2 + peakCost / 655360 ∧
    (st.ctx.metaAllocShift = 0#64 → st.availMetaPages = [] ∧ st.guardPages.length ≤ 1) ∧
    (∀ m : Nat, 1 ≤ m → st.ctx.metaAllocShift.toNat = m →
      m ≤ 40 ∧ 2 ^ m - m ≤ st.metaAreas.length ∧
      2 ^ (m + 1) - 2 - m ≤ st.metaAreas.length + st.availMetaPages.length ∧
      st.guardPages.length ≤ m + 1 ∧ st.availMetaPages.length ≤ 2 ^ m - 2)
  empty_groups_bound :
    ∀ g ∈ st.groups, g.isEmpty = true →
      0 < g.maplen ∧ 7 ≤ g.sc ∧ g.sc ≤ 38 ∧ g.maplen * 4096 ≤ 1048576 ∧
      (∀ h : g.sc < st.activeLists.length, g.metaPtr ∈ st.activeLists[g.sc]'h) ∧
      (∀ g' ∈ st.groups, g'.isEmpty = true → g'.sc = g.sc → g'.metaPtr = g.metaPtr) ∧
      (g.lastIdx = 0 → slotStride g.sc + 16 ≤ g.maplen * 4096)
  masterDom_wf :
    st.masterDom.Nodup ∧
    (∀ a : BitVec 64,
      (OwnedRwByte st a ∨ OwnedProtNoneByte st a ∨ OwnedMappedByte st a) → a ∈ st.masterDom) ∧
    (∀ a ∈ st.masterDom, ∃ r ∈ dynamicRootRegions st, InRegion r.1 r.2 a)

def MallocngAuxvConcreteWf (auxvPtr : BitVec 64)
    (preEntries : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (sufEntries : List (BitVec 64 × BitVec 64)) : Prop :=
  (∀ e ∈ preEntries, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64) ∧
  (∀ e ∈ sufEntries, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64) ∧
  preEntries.length + sufEntries.length ≤ 64 ∧
  auxvPtr.toNat + 16 * (preEntries.length + sufEntries.length + 2) ≤ 2 ^ 48 ∧
  randPtr.toNat + 16 ≤ 2 ^ 48

def MallocngAuxvAuthMap (auxvPtr : BitVec 64) : Option MallocngAuxvSnap → BitVec 64 → Option Nat
  | none => fun _ => none
  | some snap => fun k => if k = 0#64 then some (encodeAuxvSnap auxvPtr snap) else none

/-- Authoritative `auxv` ghost map paired with either the untracked `MallocngAuxvAt auxvPtr`
    existential (`snap = none`) or the concrete `auxv` table and `AT_RANDOM` secret word
    (`snap = some (...)`). -/
def MallocngAuxvState (γ : GhostName) (auxvPtr : BitVec 64)
    (snap : Option MallocngAuxvSnap) : SepProp :=
  AllocatorPrimitives.ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap auxvPtr snap) ∗
  match snap with
  | none => MallocngAuxvAt auxvPtr
  | some (preEntries, randPtr, sufEntries, nullVal, sec) =>
    ⌜MallocngAuxvConcreteWf auxvPtr preEntries randPtr sufEntries⌝ ∗
    (auxvPtr ↦₆₄*
      ((preEntries ++ [(25#64, randPtr)] ++ sufEntries ++ [(0#64, nullVal)]).flatMap
        fun (t, v) => [t, v])) ∗
    ((randPtr + 8#64) ↦₆₄ sec)

def MallocngCoreStInflightA (inflight : Nat) (γ : GhostName)
    (A : MallocngAddrs) (brkStart brk : BitVec 64) (liveCost peakCost : Nat) (st : MallocngSt) : SepProp :=
  ⌜MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st⌝ ∗
  MallocngLiveAuth γ st.liveMap ∗
  (A.ctx ↦ₛ st.ctx.toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗
  (A.replaced ↦₃₂ 0#32) ∗
  (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
  MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

abbrev MallocngCoreStA := MallocngCoreStInflightA 0

abbrev MallocngRoTablesA (A : MallocngAddrs) : SepProp :=
  MallocngRoTablesAt A

/-- Allocator-private separation-logic invariant (`MallocngCore`). -/
@[irreducible] def MallocngCoreImpl
    (γ : GhostName) (A : MallocngAddrs) (brkStart brk : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) : SepProp :=
  MallocngRoTablesA A ∗
  ∃∗ st : MallocngSt,
    ⌜MallocngCountIvsWF b ivs st⌝ ∗
    MallocngCoreStA γ A brkStart brk b.liveCost b.peakCost st

/-- Allocator and single-threaded runtime separation-logic invariant (`MallocngHeap`). -/
@[irreducible] def MallocngHeapImpl
    (γ : GhostName) (A : MallocngAddrs) (tp brkStart brk : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) : SepProp :=
  MallocngCoreImpl γ A brkStart brk b ivs ∗ MallocngRuntime A tp

theorem mallocngBlock_noWrap (γ : GhostName) (p : BitVec 64) (n : Nat) :
    MallocngBlockToken γ p n ⊢ ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ MallocngBlockToken γ p n := by
  unfold MallocngBlockToken
  refine Entails.sepExists_elim fun k => ?_
  unfold MallocngBlockTokenK
  refine Entails.pure_left fun hwf => ?_
  have hnw : p.toNat + n ≤ 2 ^ 64 := Nat.le_trans hwf.2.2.1 (by decide)
  exact Entails.pure_right hnw (Entails.sepExists_right
    (Q := fun k => ⌜MallocngBlockWf p n⌝ ∗ AllocatorPrimitives.ghostMapElem (liveGhost γ) p (natPair k n))
    k (Entails.pure_right hwf (Entails.refl _)))

/-- Concrete `MallocngIface` witness for `musl` v1.2.5 `mallocng`. -/
def mallocngIface : MallocngIface where
  MallocngHeap := MallocngHeapImpl
  MallocngCore := MallocngCoreImpl
  Block        := MallocngBlockToken
  block_noWrap := mallocngBlock_noWrap

end CaseStudies.AlloyRlp.AllocatorModel
