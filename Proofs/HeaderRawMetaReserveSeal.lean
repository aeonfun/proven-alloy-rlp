module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveRoots

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A metadata header cannot overlap any guard or unactivated page in a
well-formed heap. This uses the original region separation invariant. -/
theorem raw_meta_pn_not_header
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {a : BitVec 64}
    (hpn : OwnedProtNoneByte st a) : ¬ InRegion ma.base 24 a := by
  have hpd := hwf.regions_disjoint.1
  unfold dynamicRootRegions at hpd
  rw [List.append_assoc, List.append_assoc, pairwiseDisjoint_append_iff] at hpd
  have hmaFit := (hwf.metaAreas_wf.2.1 ma hma).2.2.1
  rcases hpn with ⟨gp, hgp, ha⟩ | ⟨p, hp, ha⟩
  · have hd := hpd.2.2 (ma.base, 4096) (List.mem_map_of_mem hma)
      (gp, 4096) (List.mem_append_left _ (List.mem_map_of_mem hgp))
    have hgpFit := (hwf.guard_avail_wf.2.1 gp hgp).2.2
    have hs := nat_sep_of_disjointRegions (by decide) (by decide) hmaFit hgpFit hd
    intro hin
    have := (inRegion_toNat (by omega)).mp hin
    have := (inRegion_toNat (by omega)).mp ha
    omega
  · have hd := hpd.2.2 (ma.base, 4096) (List.mem_map_of_mem hma)
      (p, 4096) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
    have hpFit := (hwf.guard_avail_wf.2.2.2 p hp).2.2.1
    have hs := nat_sep_of_disjointRegions (by decide) (by decide) hmaFit hpFit hd
    intro hin
    have := (inRegion_toNat (by omega)).mp hin
    have := (inRegion_toNat (by omega)).mp ha
    omega

/-- Zero filling a range has this pointwise description, including for
the empty unactivated tail of a two-page reservation. -/
theorem raw_meta_write_zero (val : BitVec 64 → BitVec 8) (b a : BitVec 64)
    (n : Nat) (hn : n ≤ 2^64) :
    writeBytesToMap val b (List.replicate n 0#8) a =
      if InRegion b n a then 0#8 else val a := by
  by_cases ha : InRegion b n a
  · rw [ite_eq_left ha]
    have hi : (a - b).toNat < n := ha
    have he : b + BitVec.ofNat 64 (a - b).toNat = a := by
      rw [BitVec.ofNat_toNat]
      bv_arith
    conv => lhs; rw [← he]
    rw [writeBytesToMap_in _ _ _ (by simpa using hi) (by simpa using hn),
      List.getElem_replicate]
  · rw [ite_eq_right ha]
    exact writeBytesToMap_out _ _ _ (by simpa using ha)

/-- After the actual metadata page promotion, the retained guard and
unused tail combine with every original PN byte into the exact future PN
map. No cancellation of the promoted page's PN assertion is used. -/
theorem raw_meta_reserve_pn
    {inflight : Nat} {base brkStart brk mb : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hwf' : MallocngWFInflight (inflight + 1) base brkStart brk liveCost peakCost
      (rawMetaReserveState st mb))
    (hpages : st.ctx.availMetaAreaCount = 0#64)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    (mb ↦ₙ List.replicate 4096 0#8) ∗
      ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8) ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
    ProtNoneByteMap (rawMetaReserveState st mb).masterDom
      (OwnedProtNoneByte (rawMetaReserveState st mb)) (rawMetaReserveState st mb).byteVal := by
  dsimp only
  let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
  let st' := rawMetaReserveState st mb
  let bv0 := writeBytesToMap st.byteVal mb (List.replicate len 0#8)
  let tailVal := writeBytesToMap st.byteVal (mb + 8192#64) (List.replicate (len - 8192) 0#8)
  let val := writeBytesToMap tailVal mb (List.replicate 4096 0#8)
  have hfitL : mb.toNat + len ≤ 2^48 := hfit
  have hge : 8192 ≤ len := by
    have := Nat.one_le_two_pow (n := st.ctx.metaAllocShift.toNat)
    dsimp only [len]
    rw [Nat.pow_succ]
    omega
  have hap : (mb + 4096#64).toNat = mb.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht : (mb + 8192#64).toNat = mb.toNat + 8192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht2 : (mb + 4096#64 + 4096#64).toNat = mb.toNat + 8192 := by
    rw [show mb + 4096#64 + 4096#64 = mb + 8192#64 by bv_arith, ht]
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
  have hout (a : BitVec 64) (ha : a ∈ st.masterDom) : ¬ InRegion mb len a := by
    obtain ⟨r, hr, hin⟩ := hwf.masterDom_wf.2.2 a ha
    have hd := hdisj r hr
    intro hinM
    exact (outsideRegion_iff_not_inRegion r.1 r.2 a).mp
      (hd.outside hinM (by omega)) hin
  have hsub (a : BitVec 64) :
      InRegion mb 4096 a ∨ InRegion (mb + 8192#64) (len - 8192) a → InRegion mb len a := by
    intro ha
    rcases ha with ha | ha
    · have := (inRegion_toNat (by omega)).mp ha
      exact (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    · have := (inRegion_toNat (by omega)).mp ha
      exact (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
  have hpIff (a : BitVec 64) : OwnedProtNoneByte st' a ↔
      OwnedProtNoneByte st a ∨ InRegion (mb + 8192#64) (len - 8192) a ∨ InRegion mb 4096 a := by
    have htail : (∃ p ∈ st'.availMetaPages, InRegion p 4096 a) ↔
        InRegion (mb + 8192#64) (len - 8192) a := by
      constructor
      · rintro ⟨p, hp, ha⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        have hi' := List.mem_range.mp hi
        have hpN : ((mb + 4096#64 + 4096#64) + BitVec.ofNat 64 (4096 * i)).toNat =
            mb.toNat + 8192 + 4096 * i := by
          rw [BitVec.toNat_add, ht2, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [len] at *; omega),
            Nat.mod_eq_of_lt (by dsimp only [len] at *; omega)]
        have := (inRegion_toNat (by rw [hpN]; dsimp only [len] at *; omega)).mp ha
        rw [hpN] at this
        exact (inRegion_toNat (by omega)).mpr ⟨by omega, by dsimp only [len] at *; omega⟩
      · intro ha
        have haN := (inRegion_toNat (by omega)).mp ha
        let i := (a.toNat - mb.toNat - 8192) / 4096
        have hi : i < 2 ^ (st.ctx.metaAllocShift.toNat + 1) - 2 := by
          dsimp only [i, len] at *
          omega
        refine ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), ?_⟩
        have hpN : ((mb + 4096#64 + 4096#64) + BitVec.ofNat 64 (4096 * i)).toNat =
            mb.toNat + 8192 + 4096 * i := by
          rw [BitVec.toNat_add, ht2, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [len] at *; omega),
            Nat.mod_eq_of_lt (by dsimp only [len] at *; omega)]
        rw [inRegion_toNat (by rw [hpN]; dsimp only [i]; omega), hpN]
        dsimp only [i]
        omega
    simp only [OwnedProtNoneByte, st', rawMetaReserveState, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, havail] at htail ⊢
    simp only [or_and_right, exists_or, exists_eq_left,
      false_and, exists_false, or_false]
    rw [htail]
    constructor
    · rintro ((ho | hg) | ht)
      · exact Or.inl ho
      · exact Or.inr (Or.inr hg)
      · exact Or.inr (Or.inl ht)
    · rintro (ho | ht | hg)
      · exact Or.inl (Or.inl ho)
      · exact Or.inr ht
      · exact Or.inl (Or.inr hg)
  have hdom : st'.masterDom = st.masterDom ++ rangeAddrs mb len := rfl
  have hpnDom : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
      ProtNoneByteMap st'.masterDom (OwnedProtNoneByte st) st.byteVal := by
    unfold ProtNoneByteMap
    rw [hdom]
    exact (SetSep_append_right_empty _ fun a ha hp =>
      hout a (hwf.masterDom_wf.2.1 a (Or.inr (Or.inl hp)))
        ((mem_rangeAddrs_iff_inRegion mb (by omega) a).mp ha)).symm
  have htailAbs := ProtNoneByteMap_absorb_slice hwf'.masterDom_wf.1
    (keep := OwnedProtNoneByte st) st.byteVal (mb + 8192#64)
    (List.replicate (len - 8192) 0#8) (by simp only [List.length_replicate]; omega)
    (fun a ha => by
      rw [List.length_replicate] at ha
      rw [hdom]
      exact List.mem_append_right _ ((mem_rangeAddrs_iff_inRegion mb (by omega) a).mpr
        (hsub a (Or.inr ha))))
    (fun a ha hp => hout a (hwf.masterDom_wf.2.1 a (Or.inr (Or.inl hp)))
      (hsub a (Or.inr (by simpa only [List.length_replicate] using ha))))
  have hguardAbs := ProtNoneByteMap_absorb_slice hwf'.masterDom_wf.1
    (keep := fun a => OwnedProtNoneByte st a ∨
      InRegion (mb + 8192#64) (List.replicate (len - 8192) 0#8).length a)
    tailVal mb (List.replicate 4096 0#8) (by simp)
    (fun a ha => by
      rw [List.length_replicate] at ha
      rw [hdom]
      exact List.mem_append_right _ ((mem_rangeAddrs_iff_inRegion mb (by omega) a).mpr
        (hsub a (Or.inl ha))))
    (fun a ha hp => by
      simp only [List.length_replicate] at ha hp
      rcases hp with hp | hp
      · exact hout a (hwf.masterDom_wf.2.1 a (Or.inr (Or.inl hp))) (hsub a (Or.inl ha))
      · have := (inRegion_toNat (by omega)).mp ha
        have := (inRegion_toNat (by omega)).mp hp
        omega)
  rw [hpnDom, htailAbs, hguardAbs]
  refine SetSep_congr (fun a _ => by simpa only [List.length_replicate, or_assoc] using
    (hpIff a).symm) ?_
  intro a _ hp
  have hpn : OwnedProtNoneByte st' a := (hpIff a).mpr (by
    simpa only [List.length_replicate, or_assoc] using hp)
  have hma : ∃ ma ∈ st'.metaAreas, ma.base = mb + 4096#64 := by
    have hm : (mb + 4096#64) ∈ (appendMetaArea st.metaAreas (mb + 4096#64)).map MetaAreaDesc.base := by
      rw [(appendMetaArea_props st.metaAreas (mb + 4096#64)).1]
      simp
    exact List.mem_map.mp hm
  have hval : st'.byteVal a = bv0 a := by
    obtain ⟨ma, hm, he⟩ := hma
    have hn := raw_meta_pn_not_header hwf' hm hpn
    rw [he] at hn
    dsimp only [st', rawMetaReserveState]
    rw [writeBytesToMap_out _ _ _ (by simpa only [metaHdrBytes_length] using hn)]
    split
    · rename_i hne
      obtain ⟨ma, hm, he⟩ := List.mem_map.mp (show (st.metaAreas.getLast hne).base ∈
          st'.metaAreas.map MetaAreaDesc.base by
        rw [show st'.metaAreas = appendMetaArea st.metaAreas (mb + 4096#64) from rfl,
          (appendMetaArea_props st.metaAreas (mb + 4096#64)).1]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.getLast_mem hne)))
      have hn := raw_meta_pn_not_header hwf' hm hpn
      rw [he] at hn
      exact writeBytesToMap_out _ _ _ (by simpa only [metaHdrBytes_length] using hn)
    · rfl
  apply congrArg (pointsTo8ProtNone a)
  rw [hval]
  change val a = bv0 a
  dsimp only [val, tailVal, bv0]
  rw [raw_meta_write_zero _ _ _ _ (by omega), raw_meta_write_zero _ _ _ _ (by omega),
    raw_meta_write_zero _ _ _ _ (by omega)]
  simp only [List.length_replicate] at hp
  rcases hp with (hp | hp) | hp
  · have hn := hout a (hwf.masterDom_wf.2.1 a (Or.inr (Or.inl hp)))
    rw [ite_eq_right hn, ite_eq_right (fun ha => hn (hsub a (Or.inl ha))),
      ite_eq_right (fun ha => hn (hsub a (Or.inr ha)))]
  · rw [ite_eq_left (hsub a (Or.inr hp)), ite_eq_left hp]
    split <;> rfl
  · rw [ite_eq_left hp, ite_eq_left (hsub a (Or.inl hp))]

/-- Reseal the exact storage returned by initialized disabled-brk
execution into the next authoritative heap core. Old links, all PN bytes,
the full reservation mapping, runtime and caller stack remain owned. -/
theorem raw_meta_reserve_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp mb : BitVec 64)
    (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hpages : st.ctx.availMetaAreaCount = 0#64) (hdisabled : st.ctx.brk = -1#64)
    (hmb : mb ≠ 0#64) (halign : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hbrk : sf.brk = entry.brk) :
    let A := rawAllocatorAddrs rawMpl
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    rawMetaReserveReturnStorage entry (entry.sp - 80#64) A.ctx mb
        (2#64 <<< (st.ctx.metaAllocShift.toNat % 64)) st.ctx.metaAllocShift tp
        st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal len ∗
      ((A.ctx + 920#64) ↦₆₄ (-1#64)) ∗ ((A.ctx + 8#64) ↦₃₂ 1#32) ∗
      ((A.ctx + 16#64) ↦₆₄ 0#64) ∗ memRegion (entry.sp - 16#64) 16 ∗
      rawMetaDisabledCoreRest γ A st ∗ memRegion (entry.sp - 224#64) 80 ⊢
    ((mb + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart sf.brk liveCost peakCost
        (rawMetaReserveState st mb) ∗ MallocngRuntime A tp ∗ stackFrame entry 224 := by
  dsimp only
  obtain ⟨_, hwf', _, _, _, _, habs, hmap⟩ := slowPathC_trans hwf hInflight hinit
    hfree hbump hpages hdisabled mb hmb halign hfit hdisj
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaReserveState st mb) at hwf'
  change (((mb + 4096#64) ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
    ((mb + 4096#64 + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
    ByteMap (rawMetaReserveState st mb).masterDom (OwnedRwByte st)
      (if hne : st.metaAreas ≠ [] then writeBytesToMap
        (writeBytesToMap st.byteVal mb (List.replicate
          (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8))
        (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret (mb + 4096#64))
        else writeBytesToMap st.byteVal mb (List.replicate
          (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8))) =
    ByteMap (rawMetaReserveState st mb).masterDom (OwnedRwByte (rawMetaReserveState st mb))
      (rawMetaReserveState st mb).byteVal at habs
  change (memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
    MappedSet st.masterDom (OwnedMappedByte st)) =
    MappedSet (rawMetaReserveState st mb).masterDom
      (OwnedMappedByte (rawMetaReserveState st mb)) at hmap
  have hout (a : BitVec 64) (ha : a ∈ st.masterDom) :
      ¬ InRegion mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) a := by
    obtain ⟨r, hr, hin⟩ := hwf.masterDom_wf.2.2 a ha
    intro hm
    exact (outsideRegion_iff_not_inRegion r.1 r.2 a).mp
      ((hdisj r hr).outside hm (by omega)) hin
  have hrw : ByteMap (rawMetaReserveState st mb).masterDom (OwnedRwByte st)
      (if hne : st.metaAreas ≠ [] then writeBytesToMap
        (writeBytesToMap st.byteVal mb (List.replicate
          (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8))
        (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret (mb + 4096#64))
        else writeBytesToMap st.byteVal mb (List.replicate
          (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8)) =
      ByteMap st.masterDom (OwnedRwByte st)
        (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
          (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret (mb + 4096#64))
          else st.byteVal) := by
    unfold ByteMap
    rw [show (rawMetaReserveState st mb).masterDom = st.masterDom ++
      rangeAddrs mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) from rfl,
      SetSep_append_right_empty _ (fun a ha hp =>
        hout a (hwf.masterDom_wf.2.1 a (Or.inl hp))
          ((mem_rangeAddrs_iff_inRegion mb (by omega) a).mp ha))]
    refine SetSep_congr (fun _ _ => Iff.rfl) ?_
    intro a ha _
    have hn : ¬ InRegion mb (List.replicate
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8).length a := by
      simpa only [List.length_replicate] using hout a ha
    split <;> simp only [writeBytesToMap, hn, dite_false]
  rw [hrw] at habs
  have htail := (raw_meta_tail_frame hwf (mb + 4096#64)).2
  have hpn := raw_meta_reserve_pn hwf hwf' hpages hfit hdisj
  have hctx := metaAreas_ctx_eqs (st' := rawMetaReserveState st mb)
    hwf rfl rfl rfl rfl rfl
  have hnewhead : (if st.ctx.metaAreaTail = 0#64 then mb + 4096#64 else st.ctx.metaAreaHead) =
      (rawMetaReserveState st mb).ctx.metaAreaHead := by
    by_cases hn : st.metaAreas = []
    · simp only [(hctx.2.2.2.2.1 hn).1, ite_true]
      exact (hctx.2.2.2.2.1 hn).2.symm
    · have ht : st.ctx.metaAreaTail ≠ 0#64 := by
        intro hz
        have hf := (hctx.2.2.2.2.2 hn).2.2
        simp only [hz, BEq.rfl] at hf
        contradiction
      simp only [ite_eq_right ht]
      exact (hctx.2.2.2.2.2 hn).2.1
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
  obtain ⟨hm, _, _, _, _⟩ := slowPathC_prep_bounds hwf hInflight hfree hbump havail
  have hword : (2#64 <<< (st.ctx.metaAllocShift.toNat % 64)) =
      BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : st.ctx.metaAllocShift.toNat < 64), Nat.shiftLeft_eq]
    rw [Nat.pow_succ]
    congr 1
    omega
  have hshift : st.ctx.metaAllocShift + 1#64 = BitVec.ofNat 64
      (st.ctx.metaAllocShift.toNat + 1) := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat]; rfl
  have hcount : (2#64 <<< (st.ctx.metaAllocShift.toNat % 64)) - 1#64 - 1#64 =
      (rawMetaReserveState st mb).ctx.availMetaAreaCount := by
    have hp : 2 ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) := by
      rw [Nat.pow_succ]
      have := Nat.one_le_two_pow (n := st.ctx.metaAllocShift.toNat)
      omega
    have hpow : 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^36 :=
      Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    rw [hword]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, rawMetaReserveState]
    omega
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    simpa [hfree, CircularDllWf] using hwf.free_bump_metas_wf.1
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      entry.brkStart sf.brk liveCost peakCost (rawMetaReserveState st mb) := by rwa [hbrk]
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaReserveState st mb).ctx hwf'.ctx_lens.1 hwf'.ctx_lens.2.1 hwf'.ctx_lens.2.2.1
    hwf'.ctx_lens.2.2.2.1 (by rw [hwf'.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA MallocngRuntime
  rw [pure_sepConj_of_true hwfF, hcells]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right errnoVal
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (raw_meta_lazy_stack_recover entry))))
  rw [raw_meta_zero_slot, ← habs, raw_meta_header_cells, ← htail, ← hpn, ← hmap]
  unfold rawMetaReserveReturnStorage rawMetaDisabledCoreRest rawMetaCoreExceptRw
  simp only [sepConj_assoc]
  apply Entails.pure_left
  intro _
  rw [hnewhead, hcount, hshift]
  simp only [CtxCells, rawMetaReserveState, hinit, hdisabled, hhead,
    ← raw_meta_libc_resolve, raw_meta_libc_addr]
  rw [show (4056 : Nat) = 24 + 4032 by rfl, pointsToBytes_replicate_split]
  have hstack : entry.sp - 80#64 - 64#64 = entry.sp - 144#64 := by bv_arith
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hstack, sepConj_assoc]
  sep_entail

/-- Complete actual initialized disabled-brk allocation, from original
core ownership through RET to the fully resealed next core. All guards in
this internal branch theorem are derived when malloc selects the branch. -/
theorem raw_meta_disabled_core_resealed [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hcount : st.ctx.availMetaCount = 0#64) (hpages : st.ctx.availMetaAreaCount = 0#64)
    (hdisabled : st.ctx.brk = -1#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => ∃∗ mb : BitVec 64,
          ⌜sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
            mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
            s0.mem.canMap mb len = true ∧
            (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
              InRegion mb len a) ∧
            (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
            MallocngMappedDelta 1 len s0.mem sf.mem ∧
            MallocngNoOrphanMappings (dynamicRootRegions st)
              (dynamicRootRegions (rawMetaReserveState st mb)) s0.mem sf.mem⌝ ∗
          ((mb + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A s0.brkStart sf.brk liveCost peakCost
            (rawMetaReserveState st mb) ∗ MallocngRuntime A tp ∗ stackFrame s0 224))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  refine SepWP.mono (raw_meta_disabled_core_mapped s0 st inflight liveCost peakCost γ tp
    hInflight hfree hcount hpages hdisabled hpc hrun hsp htp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  apply Entails.sepExists_elim
  intro mb
  apply Entails.sepExists_elim
  intro errnoVal
  apply Entails.pure_left
  rintro ⟨hx0, hne, halign, hfit, hfresh, hnew, hdisj, hdelta, hno, hwf⟩
  have hinit : st.ctx.initDone = 1#32 := by
    rcases hwf.initDone_wf with hz | hone
    · have he : st.ctx.brk = 0#64 := by rw [(hwf.initZero_wf hz).1]; rfl
      rw [hdisabled] at he
      contradiction
    · exact hone
  have hbump : st.bumpMetas = [] :=
    (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
      rw [hcount] at hpos
      exact absurd hpos (by decide)
  apply Entails.sepExists_right mb
  apply Entails.pure_right ⟨hx0, hne, halign, hfit, hfresh, hnew, hdisj, hdelta, hno⟩
  exact raw_meta_reserve_seal s0 sf st inflight liveCost peakCost γ tp mb errnoVal hwf
    hInflight hinit hfree hbump hpages hdisabled hne halign hfit hdisj hp.2.2.2.1

end CaseStudies.AlloyRlp.Proofs.Raw
