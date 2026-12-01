module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open AllocMetaFullH

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The exact guard/metadata/remainder partition covers every new mapping.
This is the pure interval argument for the concrete reserve successor; it
uses no whole-stock machine theorem or loading assumption. -/
theorem tierCAllocatorMetaReserve_no_orphans_model {st st' : MallocngSt} {m : Nat} {mb : BitVec 64}
    {m0 m1 m2 m3 : Memory}
    (hAv0 : st.availMetaPages = []) (hPowGe2 : 2 ≤ 2 ^ (m + 1)) (hPowLe36 : 2 ^ (m + 1) ≤ 2 ^ 36)
    (hMbFit : mb.toNat + 4096 * 2 ^ (m + 1) ≤ 2 ^ 48)
    (hMa' : st'.metaAreas = appendMetaArea st.metaAreas (mb + 4096#64))
    (hGp' : st'.guardPages = st.guardPages ++ [mb])
    (hAv' : st'.availMetaPages = (List.range (2 ^ (m + 1) - 2)).map (fun i => ((mb + 4096#64) + 4096#64) + BitVec.ofNat 64 (4096 * i)))
    (hGs' : st'.groups = st.groups)
    (hD01 : MallocngMappedDelta 0 0 m0 m1)
    (hInReg : (∀ a, (m2.perm a).mapped = true →
      (m1.perm a).mapped = true ∨ InRegion mb (4096 * 2 ^ (m + 1)) a))
    (hD23 : MallocngMappedDelta 0 0 m2 m3) :
    MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') m0 m3 := by
  let ap := mb + 4096#64
  have hMapBase := (appendMetaArea_props st.metaAreas ap).1
  have hMapMaPair : st'.metaAreas.map (fun ma => (ma.base, 4096)) = st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(ap, 4096)] := by
    calc st'.metaAreas.map (fun ma => (ma.base, 4096)) = ((appendMetaArea st.metaAreas ap).map MetaAreaDesc.base).map (fun b => (b, 4096)) := by rw [hMa', List.map_map]; rfl
      _ = st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(ap, 4096)] := by rw [hMapBase, List.map_append, List.map_map]; rfl
  have hSubDyn : ∀ r ∈ dynamicRootRegions st, r ∈ dynamicRootRegions st' := fun r hr => by
    unfold dynamicRootRegions at hr ⊢
    rw [hAv0, List.map_nil, List.append_nil] at hr
    rw [hMapMaPair, hGp', List.map_append, hGs']
    rcases List.mem_append.mp hr with h12 | hRg
    · rcases List.mem_append.mp h12 with hMa | hGp
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hMa)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hGp)))
    · exact List.mem_append_right _ hRg
  intro a hm3 hsrc
  rcases hsrc with hm0f | ⟨r, hr, haR⟩
  · have hm2 := mapped_mono_of_mappedDelta_zero hD23 a hm3
    rcases hInReg a hm2 with hm1 | haMb
    · rw [mapped_mono_of_mappedDelta_zero hD01 a hm1] at hm0f; cases hm0f
    · have hApNat : ap.toNat = mb.toNat + 4096 := by dsimp only [ap]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hAp4096Nat : (ap + 4096#64).toNat = mb.toNat + 8192 := by rw [BitVec.toNat_add, hApNat, BitVec.toNat_ofNat]; omega
      have haN := (inRegion_toNat (by omega)).mp haMb
      let q := (a.toNat - mb.toNat) / 4096
      have hqLt : q < 2 ^ (m + 1) := by dsimp only [q]; omega
      unfold MallocngInIntervals dynamicRootRegions
      rw [hMapMaPair, hGp', List.map_append]
      by_cases hq0 : q = 0
      · exact ⟨(mb, 4096), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.Mem.head _)))),
          (inRegion_toNat (b := mb) (n := 4096) (by omega)).mpr ⟨by omega, by dsimp only [q] at hq0; omega⟩⟩
      · by_cases hq1 : q = 1
        · exact ⟨(ap, 4096), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.Mem.head _)))),
            (inRegion_toNat (b := ap) (n := 4096) (by omega)).mpr ⟨by dsimp only [q] at hq1; omega, by dsimp only [q] at hq1; omega⟩⟩
        · let p := (ap + 4096#64) + BitVec.ofNat 64 (4096 * (q - 2))
          have hpMem : p ∈ st'.availMetaPages := by rw [hAv']; exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
          have hpN : p.toNat = mb.toNat + 4096 * q := by
            dsimp only [p]; rw [BitVec.toNat_add, hAp4096Nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          exact ⟨(p, 4096), List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hpMem)),
            (inRegion_toNat (b := p) (n := 4096) (by omega)).mpr ⟨by omega, by omega⟩⟩
  · exact ⟨r, hSubDyn r hr, haR⟩


/-- Changing permissions of existing mapped bytes adds no mapping. -/
theorem tierCAllocatorMetaReserve_mapped_setPerm (m : Memory) (addr : BitVec 64)
    (len : Nat) (perm : Perm) (a : BitVec 64) :
    ((m.setPermNonFrozen addr len perm).perm a).mapped = (m.perm a).mapped := by
  rw [Memory.perm_setPermNonFrozen]
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [h.1.2]
    rfl
  · rfl

/-- The actual reserve/promotion permission result places every newly mapped
byte in that same batch; activation adds no mappings. -/
theorem tierCAllocatorMetaReserve_new_mappings (m0 mf : Memory) (mb : BitVec 64) (len : Nat)
    (hp : mf.perm = (((m0.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm) :
    ∀ a, (mf.perm a).mapped = true →
      (m0.perm a).mapped = true ∨ InRegion mb len a := by
  intro a hm
  rw [hp, tierCAllocatorMetaReserve_mapped_setPerm, tierCAllocatorMetaReserve_mapped_setPerm,
    Memory.perm_mapZero] at hm
  split at hm
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr h.1
  · exact Or.inl hm

/-- The complete actual reserve successor leaves no orphan mappings. Both
old roots and the whole new protected/RW batch remain in its current cover. -/
theorem tierCAllocatorMetaAfterReserve_no_orphans {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (mb : BitVec 64)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (m0 mf : Memory)
    (hp : mf.perm = (((m0.mapZero mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))).setPermNonFrozen mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (tierCAllocatorMetaAfterReserve st mb)) m0 mf := by
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
  obtain ⟨hm, hlo, hhi, _, _⟩ := slowPathC_prep_bounds hw hinflight hfree hbump havail
  have hge : 2 ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) :=
    Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hle : 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^36 :=
    Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  exact tierCAllocatorMetaReserve_no_orphans_model havail hge hle hfit rfl rfl rfl rfl
    (⟨[], by simp, by simp, fun a ha => Or.inl ha⟩)
    (tierCAllocatorMetaReserve_new_mappings m0 mf mb _ hp)
    (⟨[], by simp, by simp, fun a ha => Or.inl ha⟩)

end CaseStudies.AlloyRlp.Proofs
