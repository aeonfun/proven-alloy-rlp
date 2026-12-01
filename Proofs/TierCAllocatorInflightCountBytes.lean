/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorInflightBytes
import VerifiedLibraries.Mallocng.Proofs.Accounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

private def checkMetaShiftBound : Bool :=
  (List.range 41).all fun m =>
    if 1 ≤ m then (m + 1) + (2 ^ (m + 1) - 2) ≤ 5 * (2 ^ m - m) + 4 else true

private theorem checkMetaShiftBound_true : checkMetaShiftBound = true := by
  decide +kernel

private theorem meta_guard_avail_pages_count_le {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    {peakCount : Nat}
    (hMeta : st.metaAreas.length ≤ 1 + (88 + 8 * peakCount) / 101) :
    st.metaAreas.length + st.guardPages.length + st.availMetaPages.length ≤
      10 + 6 * ((88 + 8 * peakCount) / 101) := by
  have ⟨hMetaLe, hShift0, hShiftPos⟩ := hwf.meta_pages_bound
  by_cases hZero : st.ctx.metaAllocShift = 0#64
  · have ⟨hAvNil, hGdLe⟩ := hShift0 hZero
    have hAvLen : st.availMetaPages.length = 0 := by simp [hAvNil]
    omega
  · have hPos : 1 ≤ st.ctx.metaAllocShift.toNat := by
      have : st.ctx.metaAllocShift.toNat ≠ 0 := fun h => hZero (BitVec.eq_of_toNat_eq h)
      omega
    have ⟨hmLe40, hPowLeMeta, _hSumLe, hGdLe, hAvLe0⟩ := hShiftPos st.ctx.metaAllocShift.toNat hPos rfl
    have hAvLe : st.availMetaPages.length ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) - 2 := by
      have : 2 ^ st.ctx.metaAllocShift.toNat ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hCheck := List.all_eq_true.mp checkMetaShiftBound_true st.ctx.metaAllocShift.toNat
      (List.mem_range.mpr (by omega))
    simp only [hPos, ↓reduceIte, decide_eq_true_eq] at hCheck
    omega

private theorem sum_const_bound {α : Type} {f : α → Nat} {c : Nat} {xs : List α}
    (hle : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hle x List.mem_cons_self
    have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    have hDist : (rest.length + 1) * c = c + rest.length * c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

private theorem no_claimed_slot_of_zero {st : MallocngSt} (h0 : totalClaimedSlots st = 0)
    {g : GroupDesc} (hg : g ∈ st.groups) {s : SlotState} (hs : s ∈ g.slots) :
    s ≠ .claimed := by
  intro hEq
  have hMemF : s ∈ g.slots.filter SlotState.isClaimed :=
    List.mem_filter.mpr ⟨hs, by simp [hEq, SlotState.isClaimed]⟩
  have hPos : 1 ≤ (g.slots.filter SlotState.isClaimed).length := List.length_pos_of_mem hMemF
  have hMemSum : (g.slots.filter SlotState.isClaimed).length ∈
      st.groups.map (fun h => (h.slots.filter SlotState.isClaimed).length) :=
    List.mem_map_of_mem hg
  have hLe := accounting_le_sum_of_mem hMemSum
  unfold totalClaimedSlots at h0
  omega

private theorem sum_snd_const {α : Type} (f : α → BitVec 64) (c : Nat) (xs : List α) :
    ((xs.map fun x => (f x, c)).map Prod.snd).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.mul_succ, Nat.add_comm]

/-- Count-refined current footprint during real allocator recursion.
Each nonempty root is charged to a distinct live or claimed leaf. Large
allocations cost their actual live bytes, and small groups cost at most one
MiB per leaf. No physical charge is multiplied by the ghost block minimum. -/
theorem tierCAllocator_dynamic_bytes_inflight_count_bound
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7)
    (hClaims : ∀ g ∈ st.groups, SlotState.claimed ∈ g.slots → g.sc < 48)
    {peakCount : Nat}
    (hCount : totalLiveCount st ≤ peakCount)
    (hMeta : st.metaAreas.length ≤ 1 + (88 + 8 * peakCount) / 101) :
    ((dynamicRootRegions st).map Prod.snd).sum ≤
      16818176 + 24576 * ((88 + 8 * peakCount) / 101) +
        1048576 * (peakCount + inflight) + liveCost := by
  let rootGs := st.groups.filter (fun g => decide (0 < g.maplen))
  have hDynSum :
      ((dynamicRootRegions st).map Prod.snd).sum =
      4096 * (st.metaAreas.length + st.guardPages.length + st.availMetaPages.length) +
      (rootGs.map fun g => g.maplen * 4096).sum := by
    unfold dynamicRootRegions
    simp only [List.map_append, List.sum_append, sum_snd_const]
    have hRootMap :
        ((rootGs.map fun g => (g.mem, g.maplen * 4096)).map Prod.snd) =
        (rootGs.map fun g => g.maplen * 4096) := by
      rw [List.map_map]; rfl
    rw [hRootMap]
    omega
  let empRootGs := rootGs.filter GroupDesc.isEmpty
  let nonEmpRootGs := rootGs.filter (fun g => !GroupDesc.isEmpty g)
  have hRootSplit :
      (rootGs.map fun g => g.maplen * 4096).sum =
      (empRootGs.map fun g => g.maplen * 4096).sum +
      (nonEmpRootGs.map fun g => g.maplen * 4096).sum :=
    accounting_sum_filter_partition GroupDesc.isEmpty (fun g => g.maplen * 4096) rootGs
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
  have hEmpRootBytes : (empRootGs.map fun g => g.maplen * 4096).sum ≤ 32 * 524288 := by
    let empSmall := empRootGs.filter (fun g => decide (g.sc ≤ 25))
    let empMed := empRootGs.filter (fun g => !decide (g.sc ≤ 25))
    have hSplitEmp := accounting_sum_filter_partition (fun g => decide (g.sc ≤ 25))
      (fun g => g.maplen * 4096) empRootGs
    have hSmallNd : (empSmall.map (·.metaPtr)).Nodup :=
      ((List.filter_sublist).map _).nodup hEmpNd
    have hMedNd : (empMed.map (·.metaPtr)).Nodup :=
      ((List.filter_sublist).map _).nodup hEmpNd
    have hSmallLen : empSmall.length ≤ 19 :=
      empGs_range_length_le hwf empSmall 7 19 hSmallNd
        (fun g hg => by
          have ⟨hgEmp, _⟩ := List.mem_filter.mp hg
          have ⟨hgRoot, hE⟩ := List.mem_filter.mp hgEmp
          exact ⟨(List.mem_filter.mp hgRoot).1, hE⟩)
        (fun g hg => by
          have ⟨hgEmp, hLe25B⟩ := List.mem_filter.mp hg
          have ⟨hgRoot, hE⟩ := List.mem_filter.mp hgEmp
          have hLe25 : g.sc ≤ 25 := of_decide_eq_true hLe25B
          have ⟨_, hGe7, _⟩ := hwf.empty_groups_bound g (List.mem_filter.mp hgRoot).1 hE
          omega)
    have hMedLen : empMed.length ≤ 13 :=
      empGs_range_length_le hwf empMed 26 13 hMedNd
        (fun g hg => by
          have ⟨hgEmp, _⟩ := List.mem_filter.mp hg
          have ⟨hgRoot, hE⟩ := List.mem_filter.mp hgEmp
          exact ⟨(List.mem_filter.mp hgRoot).1, hE⟩)
        (fun g hg => by
          have ⟨hgEmp, hGt25B⟩ := List.mem_filter.mp hg
          have ⟨hgRoot, hE⟩ := List.mem_filter.mp hgEmp
          have hNotLe25 : ¬ (g.sc ≤ 25) := of_decide_eq_false (by simpa using hGt25B)
          have ⟨_, _, hLe38, _⟩ := hwf.empty_groups_bound g (List.mem_filter.mp hgRoot).1 hE
          omega)
    have hSmallEach : ∀ g ∈ empSmall, g.maplen * 4096 ≤ 65536 := by
      intro g hg
      have ⟨hgEmp, hLe25B⟩ := List.mem_filter.mp hg
      have ⟨hgRoot, _⟩ := List.mem_filter.mp hgEmp
      have ⟨hgIn, hMapPosB⟩ := List.mem_filter.mp hgRoot
      exact ((hwf.groups_wf g hgIn).2.2.2.2.2.2.2.2.2.2.2.1 (of_decide_eq_true hMapPosB)).2.2.1
        (of_decide_eq_true hLe25B)
    have hMedEach : ∀ g ∈ empMed, g.maplen * 4096 ≤ 1048576 := by
      intro g hg
      have ⟨hgEmp, _⟩ := List.mem_filter.mp hg
      have ⟨hgRoot, hE⟩ := List.mem_filter.mp hgEmp
      exact (hwf.empty_groups_bound g (List.mem_filter.mp hgRoot).1 hE).2.2.2.1
    have hSmallSum := sum_const_bound hSmallEach
    have hMedSum := sum_const_bound hMedEach
    dsimp only [empSmall, empMed] at hSmallLen hMedLen hSmallSum hMedSum
    omega
  let rootMeta : GroupDesc → BitVec 64 := fun h => iterParentMeta st 7 h.metaPtr
  let groupWeight : GroupDesc → Nat := fun h =>
    (h.slots.map slotEffCost).sum +
      1048576 * ((h.slots.map slotLiveCount).sum + (h.slots.filter SlotState.isClaimed).length)
  have hEachNonEmp : ∀ g ∈ nonEmpRootGs,
      g.maplen * 4096 ≤ ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupWeight).sum := by
    intro g hg
    have ⟨hgRoot, hgNotEB⟩ := List.mem_filter.mp hg
    have ⟨hgIn, hgMapPosB⟩ := List.mem_filter.mp hgRoot
    have hgMapPos : 0 < g.maplen := of_decide_eq_true hgMapPosB
    have hgNotE : g.isEmpty = false := by simpa using hgNotEB
    have hGWf := hwf.groups_wf g hgIn
    have hParNone : g.parentMeta = none := hGWf.2.2.2.2.2.2.2.2.2.2.1.mp hgMapPos
    have hFixG : parentMetaStep st g.metaPtr = g.metaPtr := by
      simp [parentMetaStep, findGroupByMeta_of_mem hwf.groups_nodup.1 hgIn, hParNone]
    obtain ⟨leaf, hleaf, d, hdLt8, hLeafDir, hIterD, hGe25Eq⟩ :=
      descend_nonempty_group hwf hgIn hgNotE
    have hRootEq : rootMeta leaf = g.metaPtr := by
      show iterParentMeta st 7 leaf.metaPtr = g.metaPtr
      have hdEq : 7 = d + (7 - d) := by omega
      rw [hdEq, iterParentMeta_add, hIterD]
      exact iterParentMeta_fixed hFixG (7 - d)
    have hLeafInFiber : groupWeight leaf ∈
        (st.groups.filter fun h => rootMeta h == g.metaPtr).map groupWeight :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hleaf, beq_iff_eq.mpr hRootEq⟩)
    have hFiber := accounting_le_sum_of_mem hLeafInFiber
    unfold GroupDesc.hasDirectLeaf at hLeafDir
    obtain ⟨ss, hsMem, hsDir⟩ := List.any_eq_true.mp hLeafDir
    obtain ⟨idx, hIdx, hEqS⟩ := List.getElem_of_mem hsMem
    rcases hS : ss with _ | _ | _ | cm | ⟨userPtr, reqSize, effCost⟩
    · simp [hS] at hsDir
    · simp [hS] at hsDir
    · have hMemCl : SlotState.claimed ∈ leaf.slots := hS ▸ hsMem
      have hLeafSc : leaf.sc < 48 := hClaims leaf hleaf hMemCl
      have hScLt48 : g.sc < 48 := by
        rcases hGWf.1 with hh | hh
        · exact hh
        · have ⟨_, heq⟩ := hGe25Eq (by omega)
          subst heq
          omega
      have hBytes : g.maplen * 4096 ≤ 1048576 :=
        ((hGWf.2.2.2.2.2.2.2.2.2.2.2.1 hgMapPos).2.2.2 hScLt48).1
      have hClaimIn : SlotState.claimed ∈ leaf.slots.filter SlotState.isClaimed :=
        List.mem_filter.mpr ⟨hMemCl, rfl⟩
      have hClaimPos : 1 ≤ (leaf.slots.filter SlotState.isClaimed).length :=
        List.length_pos_of_mem hClaimIn
      have hW : 1048576 ≤ groupWeight leaf := by dsimp only [groupWeight]; omega
      omega
    · simp [hS] at hsDir
    · have hSlotEq : leaf.slots[idx]'hIdx = .liveUser userPtr reqSize effCost := hEqS.trans hS
      have hLeafSWf := (hwf.groups_wf leaf hleaf).slot_wf idx hIdx
      rw [hSlotEq] at hLeafSWf
      have hGe64k : 65536 ≤ effCost := by
        have hMax := hLeafSWf.2.2.2.2.2.2.2.1
        unfold VerifiedLibraries.Mallocng.MallocngMinBlockCost at hMax
        omega
      have hBytesLeEff : g.maplen * 4096 ≤ effCost + 1048576 := by
        rcases hGWf.1 with hScLt48 | hSc63
        · have hLe1M := ((hGWf.2.2.2.2.2.2.2.2.2.2.2.1 hgMapPos).2.2.2 hScLt48).1
          omega
        · have ⟨_, hLeafEqG⟩ := hGe25Eq (by omega)
          subst hLeafEqG
          have h63Le := hLeafSWf.2.2.2.2.2.2.2.2.2.2.2.1 hSc63
          omega
      have hEffInLeaf : effCost ≤ (leaf.slots.map slotEffCost).sum := by
        have hMemC : effCost ∈ leaf.slots.map slotEffCost := by
          rw [hS] at hsMem
          exact List.mem_map.mpr ⟨.liveUser userPtr reqSize effCost, hsMem, rfl⟩
        exact accounting_le_sum_of_mem hMemC
      have hCntInLeaf : 1 ≤ (leaf.slots.map slotLiveCount).sum := by
        have hMemN : 1 ∈ leaf.slots.map slotLiveCount := by
          rw [hS] at hsMem
          exact List.mem_map.mpr ⟨.liveUser userPtr reqSize effCost, hsMem, rfl⟩
        exact accounting_le_sum_of_mem hMemN
      have hW : effCost + 1048576 ≤ groupWeight leaf := by
        dsimp only [groupWeight]; omega
      omega
  have hNonEmpMetaNd : (nonEmpRootGs.map (·.metaPtr)).Nodup :=
    (((List.filter_sublist.trans List.filter_sublist).map _)).nodup hwf.groups_nodup.1
  have hFiberBound :
      (nonEmpRootGs.map fun g =>
        ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupWeight).sum).sum ≤
      (st.groups.map groupWeight).sum := by
    have hMapEq :
        (nonEmpRootGs.map fun g =>
          ((st.groups.filter fun h => rootMeta h == g.metaPtr).map groupWeight).sum) =
        ((nonEmpRootGs.map (·.metaPtr)).map fun m =>
          ((st.groups.filter fun h => rootMeta h == m).map groupWeight).sum) := by
      rw [List.map_map]; rfl
    rw [hMapEq]
    exact sum_filter_beq_le_of_nodup rootMeta groupWeight st.groups hNonEmpMetaNd
  have hWeightTotal : (st.groups.map groupWeight).sum =
      totalLiveEffCost st + 1048576 * (totalLiveCount st + totalClaimedSlots st) := by
    unfold totalLiveEffCost totalLiveCount totalClaimedSlots
    dsimp only [groupWeight]
    clear hFiberBound hEachNonEmp
    induction st.groups with
    | nil => rfl
    | cons g rest ih => simp only [List.map_cons, List.sum_cons] at *; omega
  have hEffLe : totalLiveEffCost st ≤ liveCost := hwf.effCost_le_live
  have hClaimLe : totalClaimedSlots st ≤ inflight := by
    have h := hwf.inflight_wf
    omega
  have hNonEmpBytesLe : (nonEmpRootGs.map fun g => g.maplen * 4096).sum ≤
      liveCost + 1048576 * (peakCount + inflight) := by
    have h1 := accounting_sum_map_le hEachNonEmp
    omega
  have hPagesLe := meta_guard_avail_pages_count_le hwf hMeta
  omega

end CaseStudies.AlloyRlp.Proofs
