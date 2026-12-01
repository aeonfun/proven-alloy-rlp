module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootModel
import VerifiedLibraries.Mallocng.Proofs.TryAvailHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Root publication adds exactly one dynamic interval of the actual mapped
length. No historical interval is charged twice. -/
theorem tierCRootGroupSt_roots (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx maplen : Nat) (actB : BitVec 8) (hpos : 0 < maplen) :
    let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
    (dynamicRootRegions after).length = (dynamicRootRegions st).length + 1 ∧
    ((dynamicRootRegions after).map Prod.snd).sum =
      ((dynamicRootRegions st).map Prod.snd).sum + maplen * 4096 ∧
    (mb, maplen * 4096) ∈ dynamicRootRegions after ∧
    (∀ iv ∈ dynamicRootRegions st, iv ∈ dynamicRootRegions after) := by
  dsimp only
  have he : dynamicRootRegions (tierCRootGroupSt st m mb sc lastIdx maplen actB) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++
      st.guardPages.map (fun gp => (gp, 4096)) ++
      st.availMetaPages.map (fun ap => (ap, 4096)) ++
      ((mb, maplen * 4096) :: (st.groups.filter fun g => decide (0 < g.maplen)).map
        (fun g => (g.mem, g.maplen * 4096))) := by
    simp [dynamicRootRegions, tierCRootGroupSt, tierCRootGroup, hpos]
  rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dynamicRootRegions, Nat.add_assoc]
  · simp [dynamicRootRegions, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · simp only [List.mem_append, List.mem_cons]; exact Or.inr (Or.inl trivial)
  · intro iv hiv
    simp only [dynamicRootRegions, List.mem_append] at hiv
    simp only [List.mem_append, List.mem_cons]
    rcases hiv with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- Publication consumes one reserved metadata slot and creates exactly one
claimed slot. User and metadata-area identities are unchanged. -/
theorem tierCRootGroupSt_claimed (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx maplen : Nat) (actB : BitVec 8)
    (hAct : (actB &&& 31#8).toNat ≤ lastIdx) :
    let after := tierCRootGroupSt st m mb sc lastIdx maplen actB
    totalClaimedSlots after = totalClaimedSlots st + 1 ∧
    after.reservedMetas = st.reservedMetas.tail ∧
    after.liveMap = st.liveMap ∧ after.metaAreas = st.metaAreas ∧
    after.guardPages = st.guardPages ∧ after.availMetaPages = st.availMetaPages := by
  dsimp only
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [totalClaimedSlots, tierCRootGroupSt, List.map_cons, List.sum_cons, tierCRootGroup,
    (newGroupSlots_info hAct).2.2.1]
  omega

/-- Tight class-aware bound for the newly published root. Its actual mapping
length is charged to this class, while every existing class bound survives. -/
theorem tierCRootGroupSt_group_bound (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx maplen U : Nat) (actB : BitVec 8)
    (hOld : Cost.GroupsGrpBound U st.groups)
    (hSize : maplen * 4096 ≤ Cost.grpMax sc U) :
    Cost.GroupsGrpBound U (tierCRootGroupSt st m mb sc lastIdx maplen actB).groups := by
  exact hOld.cons (fun _ _ => hSize)

/-- A real pending mapping becomes accounted for after root publication;
unchanged permissions through the stores cannot introduce another root. -/
theorem tierCRootGroupSt_no_orphan (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx maplen : Nat) (actB : BitVec 8) (hpos : 0 < maplen)
    {ivs : List (BitVec 64 × Nat)} {m0 m1 m2 mf : Memory}
    (hOld : MallocngNoOrphanMappings ivs (dynamicRootRegions st) m0 m1)
    (hNew : ∀ a, (m2.perm a).mapped = true → (m1.perm a).mapped = true ∨
      InRegion mb (maplen * 4096) a)
    (hFinal : mf.perm = m2.perm) :
    MallocngNoOrphanMappings ivs
      (dynamicRootRegions (tierCRootGroupSt st m mb sc lastIdx maplen actB)) m0 mf := by
  have hr := tierCRootGroupSt_roots st m mb sc lastIdx maplen actB hpos
  intro a hmf hsrc
  have hm2 : (m2.perm a).mapped = true := by rwa [← hFinal]
  rcases hNew a hm2 with hm1 | hin
  · obtain ⟨iv, hiv, ha⟩ := hOld a hm1 hsrc
    exact ⟨iv, hr.2.2.2 iv hiv, ha⟩
  · exact ⟨(mb, maplen * 4096), hr.2.2.1, hin⟩

end CaseStudies.AlloyRlp.Proofs
