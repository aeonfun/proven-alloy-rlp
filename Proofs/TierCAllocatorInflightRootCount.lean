module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootBounds
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem pow2_sub_ge_twelve : ∀ m : Nat, 4 ≤ m → 12 ≤ 2 ^ m - m := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = 4 + d := ⟨m - 4, by omega⟩
  clear hm
  induction d with
  | zero => decide
  | succ k ih =>
    have hPow : 2 ^ (4 + (k + 1)) = 2 * 2 ^ (4 + k) := by
      rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Tight current dynamic interval bound while real recursive allocation has
pending metadata or claimed slots. Nonempty roots are charged to distinct live
or claimed leaves; original metadata/guard-page bounds absorb the bounded
inflight allowance. The reviewed interval limit is unchanged. -/
theorem tierCAllocator_dynamic_roots_inflight_bound {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7)
    (hLiveCnt : totalLiveCount st ≤ peakCount)
    (hMetaLe : st.metaAreas.length ≤ 1 + (88 + 8 * peakCount) / 101) :
    (dynamicRootRegions st).length ≤ 48 + 2 * peakCount := by
  let rootGs := st.groups.filter (fun g => decide (0 < g.maplen))
  have hDynLen :
      (dynamicRootRegions st).length =
      (st.metaAreas.length + st.guardPages.length + st.availMetaPages.length) +
      rootGs.length := by
    unfold dynamicRootRegions
    dsimp only [rootGs]
    simp only [List.length_append, List.length_map]
  let empRootGs := rootGs.filter GroupDesc.isEmpty
  let nonEmpRootGs := rootGs.filter (fun g => !GroupDesc.isEmpty g)
  have hRootSplit : rootGs.length = empRootGs.length + nonEmpRootGs.length := by
    dsimp only [empRootGs, nonEmpRootGs]
    induction rootGs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter]
      cases GroupDesc.isEmpty x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega
  have hSubEmp : ∀ m ∈ empRootGs.map (·.metaPtr),
      m ∈ (st.groups.filter (·.isEmpty)).map (·.metaPtr) := by
    intro m hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    have ⟨hgRoot, hE⟩ := List.mem_filter.mp hg
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨(List.mem_filter.mp hgRoot).1, hE⟩)
  have hEmpNd : (empRootGs.map (·.metaPtr)).Nodup :=
    (((List.filter_sublist.trans List.filter_sublist).map _)).nodup hwf.groups_nodup.1
  have hEmpRootLen : empRootGs.length ≤ 32 := by
    have h1 := nodup_length_le_of_subset hEmpNd hSubEmp
    have h2 := emptyGroups_length_le hwf
    simp only [List.length_map] at h1
    omega
  let rootMeta : GroupDesc → BitVec 64 := fun h => iterParentMeta st 7 h.metaPtr
  let groupCnt : GroupDesc → Nat := fun h =>
    (h.slots.map slotLiveCount).sum + (h.slots.filter SlotState.isClaimed).length
  have hClaimLe : totalClaimedSlots st ≤ inflight := by have h := hwf.inflight_wf; omega
  have hEachNonEmp : ∀ g ∈ nonEmpRootGs,
      1 ≤ ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum := by
    intro g hg
    have ⟨hgRoot, hgNotEB⟩ := List.mem_filter.mp hg
    have ⟨hgIn, hgMapPosB⟩ := List.mem_filter.mp hgRoot
    have hgMapPos : 0 < g.maplen := of_decide_eq_true hgMapPosB
    have hgNotE : g.isEmpty = false := by simpa using hgNotEB
    have hParNone : g.parentMeta = none := (hwf.groups_wf g hgIn).2.2.2.2.2.2.2.2.2.2.1.mp hgMapPos
    have hFixG : parentMetaStep st g.metaPtr = g.metaPtr := by
      simp [parentMetaStep, findGroupByMeta_of_mem hwf.groups_nodup.1 hgIn, hParNone]
    obtain ⟨leaf, hleaf, d, hdLt8, hLeafDir, hIterD, _⟩ :=
      descend_nonempty_group hwf hgIn hgNotE
    have hRootEq : rootMeta leaf = g.metaPtr := by
      show iterParentMeta st 7 leaf.metaPtr = g.metaPtr
      have hdEq : 7 = d + (7 - d) := by omega
      rw [hdEq, iterParentMeta_add, hIterD]
      exact iterParentMeta_fixed hFixG (7 - d)
    unfold GroupDesc.hasDirectLeaf at hLeafDir
    obtain ⟨s, hsMem, hsDir⟩ := List.any_eq_true.mp hLeafDir
    have hLeSum : ∀ {n : Nat} {ns : List Nat}, n ∈ ns → n ≤ ns.sum := by
      intro n ns hMem; obtain ⟨as, bs, rfl⟩ := List.append_of_mem hMem; simp; omega
    have h1InLeaf : 1 ≤ groupCnt leaf := by
      rcases hS : s with _ | _ | _ | _ | ⟨userPtr, reqSize, effCost⟩
      · simp [hS] at hsDir
      · simp [hS] at hsDir
      · have hIn : SlotState.claimed ∈ leaf.slots.filter SlotState.isClaimed :=
          List.mem_filter.mpr ⟨hS ▸ hsMem, rfl⟩
        obtain ⟨as, bs, hEqL⟩ := List.append_of_mem hIn
        have h1 : 1 ≤ (leaf.slots.filter SlotState.isClaimed).length := by rw [hEqL]; simp; omega
        dsimp only [groupCnt]; omega
      · simp [hS] at hsDir
      · have hMem1 : 1 ∈ leaf.slots.map slotLiveCount := by
          rw [hS] at hsMem
          exact List.mem_map.mpr ⟨.liveUser userPtr reqSize effCost, hsMem, rfl⟩
        have h1 := hLeSum hMem1
        dsimp only [groupCnt]; omega
    have hLeafInFiber : groupCnt leaf ∈
        (st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hleaf, beq_iff_eq.mpr hRootEq⟩)
    exact Nat.le_trans h1InLeaf (hLeSum hLeafInFiber)
  have hNonEmpMetaNd : (nonEmpRootGs.map (·.metaPtr)).Nodup :=
    (((List.filter_sublist.trans List.filter_sublist).map _)).nodup hwf.groups_nodup.1
  have hFiberBound :
      (nonEmpRootGs.map fun g =>
        ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum).sum ≤
      (st.groups.map groupCnt).sum := by
    have hMapEq :
        (nonEmpRootGs.map fun g =>
          ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum) =
        ((nonEmpRootGs.map (·.metaPtr)).map fun m =>
          ((st.groups.filter fun h => rootMeta h == m).map groupCnt).sum) := by
      rw [List.map_map]; rfl
    rw [hMapEq]
    exact sum_filter_beq_le_of_nodup rootMeta groupCnt st.groups hNonEmpMetaNd
  have hCntTotal : (st.groups.map groupCnt).sum = totalLiveCount st + totalClaimedSlots st := by
    unfold totalLiveCount totalClaimedSlots
    have hsum (gs : List GroupDesc) : (gs.map groupCnt).sum =
        (gs.map fun g => (g.slots.map slotLiveCount).sum).sum +
        (gs.map fun g => (g.slots.filter SlotState.isClaimed).length).sum := by
      induction gs with
      | nil => rfl
      | cons g gs ih => simp only [List.map_cons, List.sum_cons, groupCnt, ih]; omega
    exact hsum st.groups
  have hNonEmpLenLe : nonEmpRootGs.length ≤ totalLiveCount st + totalClaimedSlots st := by
    have hMinSum : (nonEmpRootGs.map fun _ => 1).sum ≤
        (nonEmpRootGs.map fun g =>
          ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum).sum := by
      have hGen : ∀ (xs : List GroupDesc), (∀ g ∈ xs,
          1 ≤ ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum) →
          (xs.map fun _ => 1).sum ≤
            (xs.map fun g =>
              ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupCnt).sum).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hx := hxs x List.mem_cons_self
          have hr := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
          omega
      exact hGen nonEmpRootGs hEachNonEmp
    have hConst1 : (nonEmpRootGs.map fun _ => 1).sum = nonEmpRootGs.length := by
      clear hMinSum
      induction nonEmpRootGs with
      | nil => rfl
      | cons _ rest ih => simp [ih]; omega
    omega
  by_cases hShift0 : st.ctx.metaAllocShift = 0#64
  · obtain ⟨hAv0, hGp1⟩ := hwf.meta_pages_bound.2.1 hShift0
    have hAvLen : st.availMetaPages.length = 0 := by simp [hAv0]
    omega
  · have hShiftPos : 1 ≤ st.ctx.metaAllocShift.toNat := by
      rcases Nat.eq_zero_or_pos st.ctx.metaAllocShift.toNat with h0 | hPos
      · exact False.elim (hShift0 (BitVec.eq_of_toNat_eq h0))
      · exact hPos
    let m := st.ctx.metaAllocShift.toNat
    obtain ⟨hm40, hMaGe, _, hGpLe, hAvLe⟩ := hwf.meta_pages_bound.2.2 m hShiftPos rfl
    by_cases hm4 : m < 4
    · have hmCases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hmCases with hm1 | hm2 | hm3
      · rw [hm1] at hGpLe hAvLe; omega
      · rw [hm2] at hGpLe hAvLe; omega
      · rw [hm3] at hMaGe hGpLe hAvLe; omega
    · have hGe12 : 12 ≤ 2 ^ m - m := pow2_sub_ge_twelve m (by omega)
      omega


end CaseStudies.AlloyRlp.Proofs
