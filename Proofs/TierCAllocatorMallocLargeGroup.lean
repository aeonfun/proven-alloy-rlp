/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeMeta

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Pure concrete group absorption with an explicit address record. This uses
only ownership/model lemmas, with no stock-library loading assumption. -/
theorem tierCAllocatorLarge_group_bundle (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    {γ : GhostName} {brkStart brk m mb : BitVec 64}
    {liveCost peakCost len : Nat} {ivs0 : List (BitVec 64 × Nat)}
    {m0 m1 m2 m3 mf : Memory} {st1 : MallocngSt}
    (hwf1 : MallocngWFInflight 1 A.base brkStart brk liveCost peakCost st1)
    (hRes : st1.reservedMetas = [m])
    (hMbNe : mb ≠ 0#64) (hMbDiv : 4096 ∣ mb.toNat)
    (hLenPos : 4096 ≤ len) (hLenMod : len % 4096 = 0)
    (hMbBound : mb.toNat + len ≤ 2 ^ 48)
    (hMmap : MmapNewInRegion mb len m0 m1)
    (h12 : m2.perm = m1.perm)
    (hMeta : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) m2 m3)
    (h3f : mf.perm = m3.perm)
    (hDisjDyn : ∀ r ∈ dynamicRootRegions st1, DisjointRegions r.1 r.2 mb len) :
    let gNew := mkLargeGroup m mb len
    let st2 := mkLargeGroupSt st1 m mb len
    let groupBytes := unpack64 m ++ List.replicate (len - 8) 0#8
    st2.reservedMetas = [] ∧
    totalLiveCount st2 = totalLiveCount st1 ∧
    st2.metaAreas.length = st1.metaAreas.length ∧
    gNew ∈ st2.groups ∧
    0 < gNew.slots.length ∧
    gNew.slots[0]'(by simp [gNew, mkLargeGroup]) = .claimed ∧
    gNew.sc = 63 ∧
    gNew.maplen = len / 4096 ∧
    (gNew.isMmapped = true →
      ∀ a : BitVec 64, InRegion (gNew.slotStart 0) gNew.stride a → st2.byteVal a = 0#8) ∧
    MallocngNoOrphanMappings ivs0 (dynamicRootRegions st2) m0 mf ∧
    MallocngWFInflight 1 A.base brkStart brk liveCost peakCost st2 ∧
    (MallocngLiveAuth γ st1.liveMap ∗
     (A.ctx ↦ₛ ({ st1.ctx with mmapCounter := st1.ctx.mmapCounter + 1#32 }).toBytes) ∗
     (A.lock ↦₃₂ 0#32) ∗
     (A.replaced ↦₃₂ 0#32) ∗
     (A.aaReplaced ↦₃₂ 0#32) ∗
     ((A.libc + 8#64) ↦₆₄ st1.auxvPtr) ∗
     MallocngAuxvState γ st1.auxvPtr st1.auxvSnap ∗
     (m ↦ₛ gNew.metaBytes) ∗
     (mb ↦ₛ groupBytes) ∗
     memMapped mb len ∗
     ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal ∗
     ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
     MappedSet st1.masterDom (OwnedMappedByte st1) ⊢
       MallocngCoreStInflightA 1 γ A brkStart brk liveCost peakCost st2) := by
  dsimp only
  have h2_48 : (2 : Nat) ^ 48 < 2 ^ 64 := by omega
  have hMbAl : mb.toNat % 4096 = 0 := Nat.mod_eq_zero_of_dvd hMbDiv
  have hMapPos : 0 < len / 4096 := by omega
  have hCnt : totalLiveCount (mkLargeGroupSt st1 m mb len) = totalLiveCount st1 := by
    simp [totalLiveCount, mkLargeGroupSt, mkLargeGroup, slotLiveCount]
  have hZero : (mkLargeGroup m mb len).isMmapped = true →
      ∀ a : BitVec 64, InRegion ((mkLargeGroup m mb len).slotStart 0)
        (mkLargeGroup m mb len).stride a →
        (mkLargeGroupSt st1 m mb len).byteVal a = 0#8 := by
    intro _ a ha
    have hSt0 : ((mkLargeGroup m mb len).slotStart 0).toNat = mb.toNat + 16 := by
      dsimp only [mkLargeGroup, GroupDesc.slotStart, GroupDesc.storage]
      simp only [Nat.zero_mul, BitVec.add_zero]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hStr : (mkLargeGroup m mb len).stride = len - 16 := by
      dsimp only [mkLargeGroup, GroupDesc.stride]
      simp only [beq_self_eq_true, decide_eq_true hMapPos, Bool.and_self, ↓reduceIte]
      omega
    have haN := (inRegion_iff_toNat (base := (mkLargeGroup m mb len).slotStart 0)
      (n := (mkLargeGroup m mb len).stride) (by omega) a).mp ha
    let k := a.toNat - mb.toNat
    have haEq : a = mb + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haEq]
    exact mkLargeGroup_slot_zero hLenPos hMbBound (by omega) (by omega)
  have hNoOrph : MallocngNoOrphanMappings ivs0
      (dynamicRootRegions (mkLargeGroupSt st1 m mb len)) m0 mf := by
    refine mallocngNoOrphanMappings_large_mmap hMmap h12 hMeta h3f ?_ ?_
    · intro iv hiv
      unfold dynamicRootRegions at hiv ⊢
      dsimp only [mkLargeGroupSt, mkLargeGroup]
      simp only [List.filter_cons, decide_eq_true hMapPos, ↓reduceIte, List.map_cons]
      rcases List.mem_append.mp hiv with h123 | hgrp
      · exact List.mem_append_left _ h123
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hgrp)
    · unfold dynamicRootRegions
      dsimp only [mkLargeGroupSt, mkLargeGroup]
      simp only [List.filter_cons, decide_eq_true hMapPos, ↓reduceIte, List.map_cons]
      have hmul : (len / 4096) * 4096 = len := by omega
      rw [hmul]
      exact List.mem_append_right _ List.mem_cons_self
  let dummyBase := mb + BitVec.ofNat 64 len
  have hDummyNat : dummyBase.toNat = mb.toNat + len := by
    dsimp only [dummyBase]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hDisjDummy : DisjointRegions dummyBase 0x5000 mb len :=
    disjointRegions_of_nonwrap (by decide) (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hwf2Dummy := createLargeMmapGroup_wf
    (mallocngWFInflight_change_base (b2 := dummyBase) hwf1)
    hRes hMbNe hMbAl hLenPos hLenMod hMbBound hDisjDummy hDisjDyn
  have hwf2 := mallocngWFInflight_change_base (b2 := A.base) hwf2Dummy
  have hAbs := createLargeMmapGroup_absorb (γ := γ) (A := A) hwf1 hRes hMbNe hMbAl
    hLenPos hLenMod hMbBound hDisjDyn
  exact ⟨rfl, hCnt, rfl, List.mem_cons_self, by simp [mkLargeGroup], rfl, rfl, rfl,
    hZero, hNoOrph, hwf2, hAbs⟩

end CaseStudies.AlloyRlp.Proofs
