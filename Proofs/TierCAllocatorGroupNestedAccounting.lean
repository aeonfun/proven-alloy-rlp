/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedModel
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

private theorem list_set_claimed_cost_count : ∀ (xs : List SlotState) (i : Nat) (hi : i < xs.length),
    xs[i]'hi = .claimed → ∀ (m : BitVec 64),
    ((xs.set i (.liveNested m)).filter SlotState.isClaimed).length + 1 =
      (xs.filter SlotState.isClaimed).length ∧
    ((xs.set i (.liveNested m)).map slotEffCost).sum = (xs.map slotEffCost).sum ∧
    ((xs.set i (.liveNested m)).map slotLiveCount).sum = (xs.map slotLiveCount).sum
  | x :: rest, 0, _, h0, m => by
    have hx : x = .claimed := h0; subst hx
    rw [List.set_cons_zero, List.filter_cons_of_neg Bool.false_ne_true, List.filter_cons_of_pos rfl]
    simp [slotEffCost, slotLiveCount]
  | x :: rest, i + 1, hi, h, m => by
    have ⟨ih1, ih2, ih3⟩ := list_set_claimed_cost_count rest i (Nat.lt_of_succ_lt_succ hi) h m
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, ih2, ih3, and_self, and_true]
    by_cases hx : SlotState.isClaimed x = true
    · rw [List.filter_cons_of_pos hx, List.filter_cons_of_pos hx]; simp [← ih1]
    · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg hx]; exact ih1

private theorem groups_set_claimed_sum : ∀ (gs : List GroupDesc), (gs.map (·.metaPtr)).Nodup →
    ∀ {pg : GroupDesc}, pg ∈ gs → ∀ {i : Nat} (hi : i < pg.slots.length),
    pg.slots[i]'hi = .claimed → ∀ (m : BitVec 64),
    let f := fun g : GroupDesc => if g.metaPtr == pg.metaPtr then { pg with slots := pg.slots.set i (.liveNested m) } else g
    ((gs.map f).map (fun g => (g.slots.filter SlotState.isClaimed).length)).sum + 1 =
      (gs.map (fun g => (g.slots.filter SlotState.isClaimed).length)).sum ∧
    ((gs.map f).map (fun g => (g.slots.map slotEffCost).sum)).sum =
      (gs.map (fun g => (g.slots.map slotEffCost).sum)).sum ∧
    ((gs.map f).map (fun g => (g.slots.map slotLiveCount).sum)).sum =
      (gs.map (fun g => (g.slots.map slotLiveCount).sum)).sum
  | [], _, _, hpg, _, _, _, _ => by cases hpg
  | g :: rest, hnd, pg, hpg, i, hi, hcl, m => by
    obtain ⟨hNotIn, hndR⟩ := List.nodup_cons.mp hnd
    have ⟨hc1, hc2, hc3⟩ := list_set_claimed_cost_count pg.slots i hi hcl m
    rcases List.mem_cons.mp hpg with hEqPg | hpgR
    · subst hEqPg
      have hId : ∀ ls : List GroupDesc, pg.metaPtr ∉ ls.map (·.metaPtr) →
          ls.map (fun x => if x.metaPtr == pg.metaPtr then { pg with slots := pg.slots.set i (.liveNested m) } else x) = ls := by
        intro ls; induction ls with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hn
          have hne : (x.metaPtr == pg.metaPtr) = false := beq_false_of_ne fun h => hn (by rw [← h]; exact List.Mem.head _)
          simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih fun h => hn (List.Mem.tail _ h)]
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, hId rest hNotIn, List.sum_cons, hc2, hc3, and_self, and_true]; omega
    · have hNe : (g.metaPtr == pg.metaPtr) = false :=
        beq_false_of_ne fun h => by dsimp only at hNotIn; rw [h] at hNotIn; exact hNotIn (List.mem_map_of_mem hpgR)
      obtain ⟨ih1, ih2, ih3⟩ := groups_set_claimed_sum rest hndR hpgR hi hcl m
      simp only [List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ih2, ih3, and_self, and_true]; omega

/-- Nested absorption changes no root interval or its byte accounting. -/
theorem tierCNestedGroupSt_roots (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx pIdx : Nat) (pg : GroupDesc) (actB : BitVec 8) (bs : List (BitVec 8))
    (hnd : (st.groups.map (·.metaPtr)).Nodup) (hpg : pg ∈ st.groups) :
    dynamicRootRegions (tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs) =
      dynamicRootRegions st := by
  dsimp only [dynamicRootRegions, tierCNestedGroupSt, tierCNestedGroup]
  rw [List.filter_cons_of_neg (by simp), groups_set_claimed_roots st.groups hnd hpg pIdx m]

/-- The new group claims slot zero while the parent claim becomes nested;
there is no net additional claim and all live user accounting is unchanged. -/
theorem tierCNestedGroupSt_accounting (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx pIdx : Nat) (pg : GroupDesc) (actB : BitVec 8) (bs : List (BitVec 8))
    (hnd : (st.groups.map (·.metaPtr)).Nodup) (hpg : pg ∈ st.groups)
    (hpIdx : pIdx < pg.slots.length) (hcl : pg.slots[pIdx]'hpIdx = .claimed)
    (hAct : (actB &&& 31#8).toNat ≤ lastIdx) :
    let after := tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs
    totalClaimedSlots after = totalClaimedSlots st ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st := by
  dsimp only
  obtain ⟨hc, he, hl⟩ := groups_set_claimed_sum st.groups hnd hpg hpIdx hcl m
  obtain ⟨_, _, hnew, hnewE, _⟩ := newGroupSlots_info hAct
  refine ⟨?_, ?_, ?_⟩
  · simp only [totalClaimedSlots, tierCNestedGroupSt, tierCNestedGroup,
      List.map_cons, List.sum_cons, hnew]
    omega
  · simp only [totalLiveEffCost, tierCNestedGroupSt, tierCNestedGroup,
      List.map_cons, List.sum_cons, hnewE, Nat.zero_add]
    exact he
  · simpa [totalLiveCount, tierCNestedGroupSt, tierCNestedGroup,
      newGroupSlots, slotLiveCount] using hl

/-- Class-aware group bounds survive: only the parent slot state changes,
and the new nested group has no root mapping to charge. -/
theorem tierCNestedGroupSt_group_bound (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx pIdx U : Nat) (pg : GroupDesc) (actB : BitVec 8) (bs : List (BitVec 8))
    (hpg : pg ∈ st.groups) (hOld : Cost.GroupsGrpBound U st.groups) :
    Cost.GroupsGrpBound U (tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs).groups := by
  exact (hOld.map_ite pg.metaPtr
    (g1 := { pg with slots := pg.slots.set pIdx (.liveNested m) }) (hOld pg hpg)).cons
      (fun h0 _ => absurd h0 (Nat.lt_irrefl 0))

/-- Restore the same reviewed budget/CountIvs after nested absorption. -/
theorem tierCNestedGroupSt_countIvs
    {st : MallocngSt} {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {m mb : BitVec 64} {sc lastIdx pIdx : Nat} {pg : GroupDesc}
    {actB : BitVec 8} {bs : List (BitVec 8)}
    (hi : MallocngCountIvsWF b ivs st)
    (hnd : (st.groups.map (·.metaPtr)).Nodup) (hpg : pg ∈ st.groups)
    (hpIdx : pIdx < pg.slots.length) (hcl : pg.slots[pIdx]'hpIdx = .claimed)
    (hAct : (actB &&& 31#8).toNat ≤ lastIdx) :
    let after := tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs
    MallocngCountIvsWF b (dynamicRootRegions after) after := by
  dsimp only
  have hr := tierCNestedGroupSt_roots st m mb sc lastIdx pIdx pg actB bs hnd hpg
  have hl := (tierCNestedGroupSt_accounting st m mb sc lastIdx pIdx pg actB bs hnd hpg hpIdx hcl hAct).2.2
  refine ⟨hi.1, hl.symm ▸ hi.2.1, rfl, ?_, hi.2.2.2.2.1,
    tierCNestedGroupSt_group_bound st m mb sc lastIdx pIdx (b.peakCount + 6) pg actB bs hpg hi.2.2.2.2.2⟩
  rw [hr, ← hi.2.2.1]
  exact hi.2.2.2.1

end CaseStudies.AlloyRlp.Proofs
