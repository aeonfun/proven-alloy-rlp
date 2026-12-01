module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCoreGrowth
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReuseFootprint

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Byte map after the real successful brk page extension, before activation. -/
def tierCAllocatorMetaNewBrkBytes (st : MallocngSt) (brk : BitVec 64) : BitVec 64 → BitVec 8 :=
  writeBytesToMap st.byteVal brk (List.replicate 4096 0#8)

/-- Exact tail-link update in the successful brk activation. -/
def tierCAllocatorMetaBrkLinkedBytes (st : MallocngSt) (brk : BitVec 64) : BitVec 64 → BitVec 8 :=
  if hne : st.metaAreas ≠ [] then
    writeBytesToMap (tierCAllocatorMetaNewBrkBytes st brk) (st.metaAreas.getLast hne).base
      (metaHdrBytes st.ctx.secret brk)
  else tierCAllocatorMetaNewBrkBytes st brk

/-- Concrete successor of successful first-page brk growth and activation. -/
def tierCAllocatorMetaAfterBrk (st : MallocngSt) (brk : BitVec 64) : MallocngSt :=
  { st with
    ctx := { st.ctx with
      availMeta := brk + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := 0#64
      metaAreaHead := (match st.metaAreas with | [] => brk | hd :: _ => hd.base)
      metaAreaTail := brk
      availMetaAreas := brk + 4096#64
      brk := brk + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas brk
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({ base := brk, next := 0#64 } : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (brk + 24#64) :: st.reservedMetas
    masterDom := st.masterDom ++ rangeAddrs brk 4096
    byteVal := writeBytesToMap (tierCAllocatorMetaBrkLinkedBytes st brk) brk
      (metaHdrBytes st.ctx.secret 0#64) }

/-- The concrete brk activation transition with exact ownership equalities.
The actual growth SVC supplies fit/disjointness in MetaCoreGrowth; only the
upstream checked pure model transition is used here. -/
theorem tierCAllocatorMetaAfterBrk_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ -1#64) (hfit : (brk + 4096#64).toNat ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 brk 4096) :
    let after := tierCAllocatorMetaAfterBrk st brk
    (st.ctx.brk = brk ∧ brk ≠ 0#64 ∧ 4096 ∣ brk.toNat ∧ brk.toNat + 4096 ≤ 2^48) ∧
    ((brk + 24#64) ≠ 0#64 ∧ 4096 ≤ (brk + 24#64).toNat ∧
      (brk + 24#64).toNat % 8 = 0 ∧ (brk + 24#64).toNat + 40 ≤ 2^48 ∧
      (brk + 24#64) ∉ st.reservedMetas) ∧
    MallocngWFInflight (inflight + 1) base brkStart (brk + 4096#64) liveCost peakCost after ∧
    (∀ g ∈ st.groups, ∀ a : BitVec 64,
      (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → after.byteVal a = st.byteVal a) ∧
    (∀ hne : st.metaAreas ≠ [], let tb := (st.metaAreas.getLast hne).base
      ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaNewBrkBytes st brk) =
        ((tb ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗ ByteMap after.masterDom
          (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) (tierCAllocatorMetaNewBrkBytes st brk)) ∧
      ((tb ↦ₛ metaHdrBytes st.ctx.secret brk) ∗ ByteMap after.masterDom
          (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) (tierCAllocatorMetaNewBrkBytes st brk)) =
        ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaBrkLinkedBytes st brk)) ∧
    ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaNewBrkBytes st brk) =
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∧
    ((brk ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
      ((brk + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
      ByteMap after.masterDom (OwnedRwByte st) (tierCAllocatorMetaBrkLinkedBytes st brk)) =
        ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∧
    ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal =
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∧
    MappedSet after.masterDom (OwnedMappedByte after) =
      MappedSet st.masterDom (OwnedMappedByte st) := by
  exact slowPathB2_trans hw hinflight hinit hfree hbump hneg hfit hdisj

/-- Exact dynamic roots after successful brk activation: one metadata page
is added, with every old interval retained. -/
theorem tierCAllocatorMetaAfterBrk_roots (st : MallocngSt) (brk : BitVec 64) :
    dynamicRootRegions (tierCAllocatorMetaAfterBrk st brk) =
      (st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(brk, 4096)]) ++
      st.guardPages.map (fun gp => (gp, 4096)) ++
      st.availMetaPages.map (fun ap => (ap, 4096)) ++
      (st.groups.filter fun g => decide (0 < g.maplen)).map (fun g => (g.mem, g.maplen * 4096)) := by
  have hmeta : (appendMetaArea st.metaAreas brk).map (fun ma => (ma.base, 4096)) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(brk, (4096 : Nat))] := by
    calc
      _ = ((appendMetaArea st.metaAreas brk).map MetaAreaDesc.base).map
          (fun mb => (mb, (4096 : Nat))) := by rw [List.map_map]; rfl
      _ = _ := by rw [(appendMetaArea_props _ _).1, List.map_append, List.map_map]; rfl
  exact congrArg (fun mas => mas ++ st.guardPages.map (fun gp => (gp, 4096)) ++
    st.availMetaPages.map (fun ap => (ap, 4096)) ++
    (st.groups.filter fun g => decide (0 < g.maplen)).map (fun g => (g.mem, g.maplen * 4096))) hmeta

/-- Precise new-page accounting, without charging any old mapping twice. -/
theorem tierCAllocatorMetaAfterBrk_footprint (st : MallocngSt) (brk : BitVec 64) :
    let after := tierCAllocatorMetaAfterBrk st brk
    (dynamicRootRegions after).length = (dynamicRootRegions st).length + 1 ∧
    ((dynamicRootRegions after).map Prod.snd).sum =
      ((dynamicRootRegions st).map Prod.snd).sum + 4096 := by
  dsimp only
  rw [tierCAllocatorMetaAfterBrk_roots]
  constructor
  · simp only [dynamicRootRegions, List.length_append, List.length_map, List.length_singleton]
    omega
  · simp only [dynamicRootRegions, List.map_append, List.sum_append, List.map_singleton,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

/-- The successor dynamic cover is exactly the old cover plus the new page. -/
theorem tierCAllocatorMetaAfterBrk_intervals (st : MallocngSt) (brk a : BitVec 64) :
    MallocngInIntervals (dynamicRootRegions (tierCAllocatorMetaAfterBrk st brk)) a ↔
      MallocngInIntervals (dynamicRootRegions st) a ∨ InRegion brk 4096 a := by
  unfold MallocngInIntervals
  rw [tierCAllocatorMetaAfterBrk_roots]
  simp only [dynamicRootRegions, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨iv, (((hm | hnew) | hg) | hav) | hgr, hin⟩
    · exact Or.inl ⟨iv, Or.inl (Or.inl (Or.inl hm)), hin⟩
    · subst iv
      exact Or.inr hin
    · exact Or.inl ⟨iv, Or.inl (Or.inl (Or.inr hg)), hin⟩
    · exact Or.inl ⟨iv, Or.inl (Or.inr hav), hin⟩
    · exact Or.inl ⟨iv, Or.inr hgr, hin⟩
  · rintro (⟨iv, ((hm | hg) | hav) | hgr, hin⟩ | hin)
    · exact ⟨iv, Or.inl (Or.inl (Or.inl (Or.inl hm))), hin⟩
    · exact ⟨iv, Or.inl (Or.inl (Or.inr hg)), hin⟩
    · exact ⟨iv, Or.inl (Or.inr hav), hin⟩
    · exact ⟨iv, Or.inr hgr, hin⟩
    · exact ⟨(brk, 4096), Or.inl (Or.inl (Or.inl (Or.inr rfl))), hin⟩

/-- The real mapZero growth, followed by permission-preserving activation,
leaves no orphan mapping with respect to the exact successor cover. -/
theorem tierCAllocatorMetaAfterBrk_no_orphans (st : MallocngSt) (brk : BitVec 64)
    (before after : Memory) (hp : after.perm = (before.mapZero brk 4096).perm) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (tierCAllocatorMetaAfterBrk st brk)) before after := by
  intro a hm hsrc
  apply (tierCAllocatorMetaAfterBrk_intervals st brk a).mpr
  rw [hp, Memory.perm_mapZero] at hm
  split at hm
  · rename_i hnew
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnew
    exact Or.inr hnew.1
  · rcases hsrc with hnew | hin
    · rw [hm] at hnew
      contradiction
    · exact Or.inl hin

end CaseStudies.AlloyRlp.Proofs
