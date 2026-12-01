module

public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Internal small-allocator flow invariant, derived at quiescent entry. -/
def TierCSmallClaims (st : MallocngSt) : Prop :=
  ∀ g ∈ st.groups, SlotState.claimed ∈ g.slots → g.sc < 48

/-- Exact class/claimed-slot shape retained by the real non-pop reuse blocks.
Links, masks, active bytes and free-slot activation may change. -/
def TierCSlotClaimsPres (before after : MallocngSt) : Prop :=
  after.groups.map (fun g => (g.sc, g.slots.filter SlotState.isClaimed)) =
    before.groups.map (fun g => (g.sc, g.slots.filter SlotState.isClaimed))

theorem TierCSlotClaimsPres.refl (st : MallocngSt) : TierCSlotClaimsPres st st := rfl

theorem TierCSlotClaimsPres.trans {s0 s1 s2 : MallocngSt}
    (h01 : TierCSlotClaimsPres s0 s1) (h12 : TierCSlotClaimsPres s1 s2) :
    TierCSlotClaimsPres s0 s2 := Eq.trans h12 h01

theorem TierCSlotClaimsPres.of_groups {s0 sf : MallocngSt} (h : sf.groups = s0.groups) :
    TierCSlotClaimsPres s0 sf := by simp only [TierCSlotClaimsPres, h]

theorem TierCSlotClaimsPres.count {s0 sf : MallocngSt} (h : TierCSlotClaimsPres s0 sf) :
    totalClaimedSlots sf = totalClaimedSlots s0 := by
  have he := congrArg (fun xs : List (Nat × List SlotState) => (xs.map (fun p => p.2.length)).sum) h
  simpa only [List.map_map, Function.comp_def, totalClaimedSlots] using he

theorem TierCSlotClaimsPres.small {s0 sf : MallocngSt} (h : TierCSlotClaimsPres s0 sf)
    (hs : TierCSmallClaims s0) : TierCSmallClaims sf := by
  intro g hg hc
  have hm : (g.sc, g.slots.filter SlotState.isClaimed) ∈
      s0.groups.map (fun u => (u.sc, u.slots.filter SlotState.isClaimed)) :=
    h ▸ List.mem_map_of_mem hg
  obtain ⟨g0, hg0, he⟩ := List.mem_map.mp hm
  have hSc : g0.sc = g.sc := congrArg Prod.fst he
  have hSlots : g0.slots.filter SlotState.isClaimed = g.slots.filter SlotState.isClaimed := congrArg Prod.snd he
  have hcF : SlotState.claimed ∈ g.slots.filter SlotState.isClaimed :=
    List.mem_filter.mpr ⟨hc, rfl⟩
  have hc0 : SlotState.claimed ∈ g0.slots := (List.mem_filter.mp (hSlots.symm ▸ hcF)).1
  exact hSc ▸ hs g0 hg0 hc0

/-- Lift a concrete per-group class/claim-shape preservation fact to the
whole current state, without any pointer or allocation-success assumption. -/
theorem TierCSlotClaimsPres.map {s0 sf : MallocngSt} (f : GroupDesc → GroupDesc)
    (hf : sf.groups = s0.groups.map f)
    (hs : ∀ g ∈ s0.groups,
      (f g).sc = g.sc ∧ (f g).slots.filter SlotState.isClaimed = g.slots.filter SlotState.isClaimed) :
    TierCSlotClaimsPres s0 sf := by
  simp only [TierCSlotClaimsPres, hf, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro g hg
  exact Prod.ext (hs g hg).1 (hs g hg).2

/-- A concrete single-group update preserves claims when its new free-slot
representation retains the old class and claimed-slot filter. -/
theorem TierCSlotClaimsPres.replace {s0 sf : MallocngSt} {g g1 : GroupDesc}
    (hNd : (s0.groups.map (·.metaPtr)).Nodup) (hg : g ∈ s0.groups)
    (hf : sf.groups = s0.groups.map (fun u => if u.metaPtr == g.metaPtr then g1 else u))
    (hSc : g1.sc = g.sc)
    (hSlots : g1.slots.filter SlotState.isClaimed = g.slots.filter SlotState.isClaimed) :
    TierCSlotClaimsPres s0 sf := by
  apply TierCSlotClaimsPres.map _ hf
  intro u hu
  by_cases hm : (u.metaPtr == g.metaPtr) = true
  · have he := mem_groups_eq_of_metaPtr hNd hu hg (beq_iff_eq.mp hm)
    subst u
    simpa only [beq_self_eq_true, ↓reduceIte] using And.intro hSc hSlots
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, and_self]

/-- Actual freeInactive-to-freeAvail activation changes no claimed slot,
including every selected/nonselected index. -/
theorem tierCSlotClaims_activate_filter (xs : List SlotState)
    (p : Nat → Prop) [DecidablePred p] :
    ((List.ofFn fun i : Fin xs.length =>
      if p i.1 ∧ xs[i.1]'i.2 = .freeInactive then .freeAvail else xs[i.1]'i.2).filter SlotState.isClaimed) =
      xs.filter SlotState.isClaimed := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    simp only [List.filter_cons]
    rw [ih (fun i => p (i + 1))]
    cases x <;> by_cases hp : p 0 <;> simp [hp, SlotState.isClaimed]

end CaseStudies.AlloyRlp.Proofs
