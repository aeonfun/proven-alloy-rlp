module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFinish
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaHelpers2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000

/-- Exact byte-map update when linking a reused page to an existing tail. -/
def tierCAllocatorMetaLinkedBytes (st : MallocngSt) : BitVec 64 → BitVec 8 :=
  if hne : st.metaAreas ≠ [] then
    writeBytesToMap st.byteVal (st.metaAreas.getLast hne).base
      (metaHdrBytes st.ctx.secret st.ctx.availMetaAreas)
  else st.byteVal

/-- Concrete state after the original available-page activation. The first
slot is carved into reservedMetas, with every unrelated group/live token and
mapping reservation retained. -/
def tierCAllocatorMetaAfterReuse (st : MallocngSt) (brkStart brk : BitVec 64) : MallocngSt :=
  let ap := st.ctx.availMetaAreas
  let count := st.ctx.availMetaAreaCount - 1#64
  { st with
    ctx := { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := count
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas ap
    mmapMetaAreas := ((appendMetaArea st.metaAreas ap).map (·.base)).filter
      (fun mb => !decide (InRegion brkStart (brk.toNat - brkStart.toNat) mb))
    availMetaPages := (List.range count.toNat).map
      (fun i => (ap + 4096#64) + BitVec.ofNat 64 (4096 * i))
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({ base := ap, next := 0#64 } : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    byteVal := writeBytesToMap (tierCAllocatorMetaLinkedBytes st) ap (metaHdrBytes st.ctx.secret 0#64) }

/-- Reuse activation preserves the complete upstream WF and all exact
resource equalities. This uses the checked upstream pure model transition,
without invoking its whole-stock placement/loading machine theorem. -/
theorem tierCAllocatorMetaAfterReuse_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64) :
    let ap := st.ctx.availMetaAreas
    let after := tierCAllocatorMetaAfterReuse st brkStart brk
    (4096 ≤ ap.toNat ∧ ap.toNat % 4096 = 0 ∧ ap.toNat + 4096 ≤ 2^48) ∧
    ((ap + 24#64) ≠ 0#64 ∧ 4096 ≤ (ap + 24#64).toNat ∧
      (ap + 24#64).toNat % 8 = 0 ∧ (ap + 24#64).toNat + 40 ≤ 2^48 ∧
      (ap + 24#64) ∉ st.reservedMetas) ∧
    MallocngWFInflight (inflight + 1) base brkStart brk liveCost peakCost after ∧
    (∀ g ∈ st.groups, ∀ a : BitVec 64,
      (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → after.byteVal a = st.byteVal a) ∧
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
      ((ap ↦ₙ List.replicate 4096 0#8) ∗
        ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal) ∧
    (∀ hne : st.metaAreas ≠ [], let tb := (st.metaAreas.getLast hne).base
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
        ((tb ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
          ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) ∧
      ((tb ↦ₛ metaHdrBytes st.ctx.secret ap) ∗
        ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) =
          ByteMap st.masterDom (OwnedRwByte st) (tierCAllocatorMetaLinkedBytes st)) ∧
    ((ap ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
      ((ap + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
      ByteMap st.masterDom (OwnedRwByte st) (tierCAllocatorMetaLinkedBytes st)) =
        ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∧
    MappedSet after.masterDom (OwnedMappedByte after) =
      MappedSet st.masterDom (OwnedMappedByte st) := by
  exact slowPathA_trans hw hinflight hinit hfree hbump hcount

/-- Activation changes which allocator domain owns the page, but preserves
its exact dynamic interval cover. No historic transient mappings accumulate. -/
theorem tierCAllocatorMetaAfterReuse_intervals {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64) :
    ∀ a, MallocngInIntervals (dynamicRootRegions (tierCAllocatorMetaAfterReuse st brkStart brk)) a ↔
      MallocngInIntervals (dynamicRootRegions st) a := by
  have hpos : 0 < st.ctx.availMetaAreaCount.toNat :=
    Nat.pos_of_ne_zero fun h0 => hcount (BitVec.eq_of_toNat_eq h0)
  have hcnt : st.ctx.availMetaAreaCount.toNat =
      (st.ctx.availMetaAreaCount - 1#64).toNat + 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; exact hpos), BitVec.toNat_ofNat]
    omega
  have hav : st.availMetaPages = st.ctx.availMetaAreas ::
      (List.range (st.ctx.availMetaAreaCount - 1#64).toNat).map
        (fun i => (st.ctx.availMetaAreas + 4096#64) + BitVec.ofNat 64 (4096 * i)) := by
    rw [hw.guard_avail_wf.2.2.1, hcnt, List.range_succ_eq_map, List.map_cons]
    simp only [Nat.mul_zero, BitVec.add_zero, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    bv_arith
  have hmeta : (appendMetaArea st.metaAreas st.ctx.availMetaAreas).map
      (fun ma => (ma.base, 4096)) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(st.ctx.availMetaAreas, 4096)] := by
    have hp := (appendMetaArea_props st.metaAreas st.ctx.availMetaAreas).1
    calc
      _ = ((appendMetaArea st.metaAreas st.ctx.availMetaAreas).map MetaAreaDesc.base).map
          (fun mb => (mb, (4096 : Nat))) := by rw [List.map_map]; rfl
      _ = _ := by rw [hp, List.map_append, List.map_map]; rfl

  intro a
  unfold MallocngInIntervals dynamicRootRegions
  simp only [tierCAllocatorMetaAfterReuse, hmeta, hav, List.map_cons, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro ⟨iv, hiv, hin⟩
  · refine ⟨iv, ?_, hin⟩
    rcases hiv with (((hm | ha) | hg) | hav) | hr
    · exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inl (Or.inr hg))
    · exact Or.inl (Or.inr (Or.inr hav))
    · exact Or.inr hr
  · refine ⟨iv, ?_, hin⟩
    rcases hiv with ((hm | hg) | (ha | hav)) | hr
    · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    · exact Or.inl (Or.inl (Or.inr hg))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
    · exact Or.inl (Or.inr hav)
    · exact Or.inr hr

end CaseStudies.AlloyRlp.Proofs
