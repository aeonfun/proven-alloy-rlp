module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazySealed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A genuinely fresh actual mmap range cannot overlap any original
metadata, guard or root group. The original core supplies the byte/mapping
ownership used in the proof; no separate allocator disjointness premise. -/
theorem raw_meta_fresh_roots {inflight : Nat} {base brkStart brk mb : BitVec 64}
    {liveCost peakCost len : Nat} {st : MallocngSt} {m : Memory} {R : SepProp}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (havail : st.availMetaPages = []) (halign : 4096 ∣ mb.toNat)
    (hge : 8192 ≤ len) (hfit : mb.toNat + len ≤ 2^48)
    (hfresh : m.canMap mb len = true)
    (hm : m ⊨ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗ R) :
    ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len := by
  intro r hr
  unfold dynamicRootRegions at hr
  simp only [List.mem_append] at hr
  rcases hr with ((hmaList | hgpList) | hapList) | hrgList
  · obtain ⟨ma, hma, rfl⟩ := List.mem_map.mp hmaList
    dsimp only
    have hmaB := hwf.metaAreas_wf.2.1 ma hma
    refine disjointRegions_of_nat_bounds (by decide) (by omega) hmaB.2.2.1 hfit
      (Classical.byContradiction fun hno => ?_)
    have hxIn : InRegion mb len ma.base := (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    have ⟨hOwn, hDom⟩ := metaArea_base_ownedRw hwf hma
    have hEx := ByteMap_extract_slice hwf.masterDom_wf.1 st.byteVal ma.base (n := 1) (by decide)
      (fun a ha => (show a = ma.base from BitVec.eq_of_toNat_eq (by
        have := (inRegion_toNat (by omega)).mp ha; omega)) ▸ hDom)
      (fun a ha => (show a = ma.base from BitVec.eq_of_toNat_eq (by
        have := (inRegion_toNat (by omega)).mp ha; omega)) ▸ hOwn)
    have hm' := hm
    rw [hEx, sepConj_assoc] at hm'
    have hRw := (IsBlock.pointsToBytes ma.base (readBytesFromMap st.byteVal ma.base 1)).perm_rw
      hm' (a := ma.base) (by simp [InRegion, readBytesFromMap_length])
    have hu := Memory.unmapped_of_canMap hfresh hxIn
    rw [hRw] at hu
    contradiction
  · obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp hgpList
    dsimp only
    have hgpB := hwf.guard_avail_wf.2.1 gp hgp
    refine disjointRegions_of_nat_bounds (by decide) (by omega) hgpB.2.2 hfit
      (Classical.byContradiction fun hno => ?_)
    have hxIn : InRegion mb len gp := (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    have hOwn : OwnedProtNoneByte st gp := Or.inl ⟨gp, hgp, by simp [InRegion]⟩
    have hDom := hwf.masterDom_wf.2.1 gp (Or.inr (Or.inl hOwn))
    have hEx := ProtNoneByteMap_extract_slice hwf.masterDom_wf.1 st.byteVal gp (n := 1) (by decide)
      (fun a ha => (show a = gp from BitVec.eq_of_toNat_eq (by
        have := (inRegion_toNat (by omega)).mp ha; omega)) ▸ hDom)
      (fun a ha => (show a = gp from BitVec.eq_of_toNat_eq (by
        have := (inRegion_toNat (by omega)).mp ha; omega)) ▸ hOwn)
    have hm' : m ⊨ ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        (ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
          MappedSet st.masterDom (OwnedMappedByte st) ∗ R) :=
      Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
    rw [hEx, sepConj_assoc] at hm'
    have hPn := (IsBlockProtNone.pointsToBytesProtNone_len
      (readBytesFromMap_length st.byteVal gp 1)).perm_protNone hm'
      (a := gp) (by simp [InRegion])
    have hu := Memory.unmapped_of_canMap hfresh hxIn
    rw [hPn] at hu
    contradiction
  · rw [havail] at hapList
    cases hapList
  · obtain ⟨rg, hrgFilt, rfl⟩ := List.mem_map.mp hrgList
    dsimp only
    obtain ⟨hrg, hrgMlB⟩ := List.mem_filter.mp hrgFilt
    have hrgMl : 0 < rg.maplen := of_decide_eq_true hrgMlB
    obtain ⟨_, _, _, _, _, _, hrgFit, _⟩ := hwf.groups_wf rg hrg
    have hrgTot : rg.totalBytes = rg.maplen * 4096 := by simp [GroupDesc.totalBytes, hrgMl]
    rw [hrgTot] at hrgFit
    have hEx := MappedSet_extract_slice hwf.masterDom_wf.1 (keep := OwnedMappedByte st)
      rg.mem (n := rg.maplen * 4096) (by omega)
      (fun a ha => hwf.masterDom_wf.2.1 a
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rg, hrg, hrgMl, ha⟩))))))
      (fun a ha => Or.inr (Or.inr (Or.inr ⟨rg, hrg, hrgMl, ha⟩)))
    have hm' : m ⊨ MappedSet st.masterDom (OwnedMappedByte st) ∗
        (ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
          ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ R) :=
      Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
    rw [hEx, sepConj_assoc] at hm'
    refine disjointRegions_of_nat_bounds (by omega) (by omega) hrgFit hfit
      (Classical.byContradiction fun hno => ?_)
    let a := BitVec.ofNat 64 (max rg.mem.toNat mb.toNat)
    have ha : a.toNat = max rg.mem.toNat mb.toNat := by
      dsimp only [a]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hinR : InRegion rg.mem (rg.maplen * 4096) a :=
      (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    have hinM : InRegion mb len a := (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    have hMapped := Satisfies.perm_mapped_of_memMapped hm' hinR
    have hUnmapped := Memory.unmapped_of_canMap hfresh hinM
    rw [hMapped] at hUnmapped
    contradiction

end CaseStudies.AlloyRlp.Proofs.Raw
