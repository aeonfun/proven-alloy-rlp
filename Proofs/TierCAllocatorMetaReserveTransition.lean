module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCoreReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Exact byte map after reserving a protected metadata batch. -/
def tierCAllocatorMetaReserveBytes (st : MallocngSt) (mb : BitVec 64) : BitVec 64 → BitVec 8 :=
  writeBytesToMap st.byteVal mb
    (List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8)

def tierCAllocatorMetaReserveLinkedBytes (st : MallocngSt) (mb : BitVec 64) : BitVec 64 → BitVec 8 :=
  if hne : st.metaAreas ≠ [] then
    writeBytesToMap (tierCAllocatorMetaReserveBytes st mb) (st.metaAreas.getLast hne).base
      (metaHdrBytes st.ctx.secret (mb + 4096#64))
  else tierCAllocatorMetaReserveBytes st mb

/-- Concrete state after the new batch's first metadata page is promoted,
linked and carved. The guard and remaining protected pages remain owned. -/
def tierCAllocatorMetaAfterReserve (st : MallocngSt) (mb : BitVec 64) : MallocngSt :=
  let m := st.ctx.metaAllocShift.toNat
  let ap := mb + 4096#64
  let len := 4096 * 2 ^ (m + 1)
  { st with
    ctx := { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := BitVec.ofNat 64 (2 ^ (m + 1) - 2)
      metaAllocShift := BitVec.ofNat 64 (m + 1)
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas ap
    mmapMetaAreas := st.mmapMetaAreas ++ [ap]
    guardPages := st.guardPages ++ [mb]
    mmapGuardPages := st.mmapGuardPages ++ [mb]
    availMetaPages := (List.range (2 ^ (m + 1) - 2)).map
      (fun i => (ap + 4096#64) + BitVec.ofNat 64 (4096 * i))
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({ base := ap, next := 0#64 } : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := st.masterDom ++ rangeAddrs mb len
    byteVal := writeBytesToMap (tierCAllocatorMetaReserveLinkedBytes st mb) ap
      (metaHdrBytes st.ctx.secret 0#64) }

/-- Full concrete transition and exact ownership equations for a newly
reserved batch. Disjointness is derived by MetaCoreReserve from actual
returned batch ownership. Only the upstream pure transition is used here. -/
theorem tierCAllocatorMetaAfterReserve_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (hneg : st.ctx.brk = -1#64)
    (mb : BitVec 64) (hne : mb ≠ 0#64) (hal : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let ap := mb + 4096#64
    let after := tierCAllocatorMetaAfterReserve st mb
    ((ap + 24#64) ≠ 0#64 ∧ 4096 ≤ (ap + 24#64).toNat ∧
      (ap + 24#64).toNat % 8 = 0 ∧ (ap + 24#64).toNat + 40 ≤ 2^48 ∧
      (ap + 24#64) ∉ st.reservedMetas) ∧
    MallocngWFInflight (inflight + 1) base brkStart brk liveCost peakCost after ∧
    (∀ g ∈ st.groups, ∀ a : BitVec 64,
      (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → after.byteVal a = st.byteVal a) ∧
    ((mb ↦ₙ List.replicate len 0#8) ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal) =
        ((ap ↦ₙ List.replicate 4096 0#8) ∗
          ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal) ∧
    (∀ hne : st.metaAreas ≠ [], let tb := (st.metaAreas.getLast hne).base
      ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaReserveBytes st mb) =
        ((tb ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗ ByteMap after.masterDom
          (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) (tierCAllocatorMetaReserveBytes st mb)) ∧
      ((tb ↦ₛ metaHdrBytes st.ctx.secret ap) ∗ ByteMap after.masterDom
          (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) (tierCAllocatorMetaReserveBytes st mb)) =
        ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaReserveLinkedBytes st mb)) ∧
    ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaReserveBytes st mb) =
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∧
    ((ap ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
      ((ap + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
      ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaReserveLinkedBytes st mb)) =
        ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∧
    (memMapped mb len ∗ MappedSet st.masterDom (OwnedMappedByte st)) =
      MappedSet after.masterDom (OwnedMappedByte after) := by
  exact slowPathC_trans hw hinflight hinit hfree hbump hcount hneg mb hne hal hfit hdisj

/-- Reserving a batch adds precisely its page count and bytes to the
current cover, independent of the allocator's historical mapping sequence. -/
theorem tierCAllocatorMetaAfterReserve_footprint {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hcount : st.ctx.availMetaAreaCount = 0#64) (mb : BitVec 64) :
    let pages := 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let after := tierCAllocatorMetaAfterReserve st mb
    (dynamicRootRegions after).length = (dynamicRootRegions st).length + pages ∧
    ((dynamicRootRegions after).map Prod.snd).sum =
      ((dynamicRootRegions st).map Prod.snd).sum + 4096 * pages := by
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
  have hmeta := (appendMetaArea_props st.metaAreas (mb + 4096#64)).2.1
  have hpages : 2 ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) :=
    Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hsum : ∀ {α : Type} (xs : List α),
      (xs.map (fun _ => (4096 : Nat))).sum = 4096 * xs.length := by
    intro α xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  dsimp only
  constructor
  · simp only [dynamicRootRegions, tierCAllocatorMetaAfterReserve, havail, List.length_append,
      List.length_map, List.length_range, List.length_singleton, List.length_nil, hmeta]
    omega
  · simp only [dynamicRootRegions, tierCAllocatorMetaAfterReserve, havail, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, hsum, List.length_append,
      List.length_singleton, List.length_nil, List.length_range, hmeta]
    omega

end CaseStudies.AlloyRlp.Proofs
