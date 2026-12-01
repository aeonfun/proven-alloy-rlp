module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveReframe

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact pages created by a metadata reservation cover its entire
range, including the guard and every as-yet unactivated page. -/
theorem raw_meta_reserve_page_cover (mb : BitVec 64) (pages : Nat)
    (hpages : 2 ≤ pages) (hfit : mb.toNat + 4096 * pages ≤ 2^48)
    (a : BitVec 64) :
    InRegion mb (4096 * pages) a ↔
      InRegion mb 4096 a ∨ InRegion (mb + 4096#64) 4096 a ∨
        ∃ p ∈ (List.range (pages - 2)).map
          (fun i => (mb + 4096#64 + 4096#64) + BitVec.ofNat 64 (4096 * i)),
          InRegion p 4096 a := by
  have hap : (mb + 4096#64).toNat = mb.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htail : (mb + 4096#64 + 4096#64).toNat = mb.toNat + 8192 := by
    rw [BitVec.toNat_add, hap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpNat (i : Nat) (hi : i < pages - 2) :
      ((mb + 4096#64 + 4096#64) + BitVec.ofNat 64 (4096 * i)).toNat =
        mb.toNat + 8192 + 4096 * i := by
    rw [BitVec.toNat_add, htail, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro ha
    have haN := (inRegion_toNat (by omega)).mp ha
    by_cases hguard : a.toNat < mb.toNat + 4096
    · exact Or.inl ((inRegion_toNat (by omega)).mpr ⟨haN.1, hguard⟩)
    · by_cases hmeta : a.toNat < mb.toNat + 8192
      · exact Or.inr (Or.inl ((inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩))
      · let i := (a.toNat - mb.toNat - 8192) / 4096
        have hi : i < pages - 2 := by dsimp only [i]; omega
        refine Or.inr (Or.inr ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), ?_⟩)
        rw [inRegion_toNat (by rw [hpNat i hi]; dsimp only [i]; omega), hpNat i hi]
        dsimp only [i]
        omega
  · intro ha
    rcases ha with hg | hm | ⟨p, hp, ha⟩
    · have haN := (inRegion_toNat (by omega)).mp hg
      exact (inRegion_toNat (by omega)).mpr ⟨haN.1, by omega⟩
    · have haN := (inRegion_toNat (by omega)).mp hm
      exact (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      have haN := (inRegion_toNat (by rw [hpNat i hi']; omega)).mp ha
      rw [hpNat i hi'] at haN
      exact (inRegion_toNat (by omega)).mpr ⟨by omega, by omega⟩

/-- Reservation adds exactly its fresh range to the root cover. Old roots
remain covered even when the old metadata tail's link changes. -/
theorem raw_meta_reserve_root_cover (st : MallocngSt) (mb : BitVec 64)
    (havail : st.availMetaPages = [])
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (a : BitVec 64) :
    MallocngInIntervals (dynamicRootRegions (rawMetaReserveState st mb)) a ↔
      MallocngInIntervals (dynamicRootRegions st) a ∨
        InRegion mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) a := by
  have hmeta : (appendMetaArea st.metaAreas (mb + 4096#64)).map
      (fun ma => (ma.base, 4096)) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(mb + 4096#64, 4096)] := by
    calc
      _ = ((appendMetaArea st.metaAreas (mb + 4096#64)).map MetaAreaDesc.base).map
          (fun b => (b, 4096)) := by rw [List.map_map]; rfl
      _ = _ := by
        rw [(appendMetaArea_props st.metaAreas (mb + 4096#64)).1,
          List.map_append, List.map_map]
        rfl
  have hpages : 2 ≤ 2 ^ (st.ctx.metaAllocShift.toNat + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := st.ctx.metaAllocShift.toNat)
    omega
  rw [raw_meta_reserve_page_cover mb _ hpages hfit a]
  simp only [MallocngInIntervals, dynamicRootRegions, rawMetaReserveState, hmeta,
    havail, List.map_append, List.map_cons, List.map_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil]
  simp only [or_and_right, exists_or, exists_eq_left, or_false]
  constructor
  · rintro ((((hm | hm) | (hg | hg)) | hp) | hgroup)
    · exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inl (Or.inl (Or.inr hg))
    · exact Or.inr (Or.inl hg)
    · apply Or.inr (Or.inr (Or.inr ?_))
      obtain ⟨r, hr, ha⟩ := hp
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact ⟨p, hp, ha⟩
    · exact Or.inl (Or.inr hgroup)
  · rintro ((hm | hg) | (hg | hm | ⟨p, hp, ha⟩))
    · rcases hm with hm | hg
      · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl hg)))
    · exact Or.inr hg
    · exact Or.inl (Or.inl (Or.inr (Or.inr hg)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
    · exact Or.inl (Or.inr ⟨(p, 4096), List.mem_map_of_mem hp, ha⟩)

/-- The exact root cover turns the actual mapping transition into the
no-orphan law needed when this reservation is composed into malloc. -/
theorem raw_meta_reserve_no_orphan (st : MallocngSt) (mb : BitVec 64)
    {m0 mf : Memory} (havail : st.availMetaPages = [])
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hnew : ∀ a, (mf.perm a).mapped = true → (m0.perm a).mapped = true ∨
      InRegion mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) a) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (rawMetaReserveState st mb)) m0 mf := by
  intro a hm hsrc
  apply (raw_meta_reserve_root_cover st mb havail hfit a).mpr
  rcases hsrc with hnew0 | hold
  · rcases hnew a hm with hold | hin
    · rw [hold] at hnew0
      contradiction
    · exact Or.inr hin
  · exact Or.inl hold

/-- Retain the exact fresh-range mapping cover as the stock quantitative
delta, without losing the identity of the actual reservation. -/
theorem raw_meta_reserve_mapped_delta {m0 mf : Memory} {mb : BitVec 64} {len : Nat}
    (hnew : ∀ a, (mf.perm a).mapped = true → (m0.perm a).mapped = true ∨
      InRegion mb len a) : MallocngMappedDelta 1 len m0 mf := by
  refine ⟨[(mb, len)], by simp, by simp, ?_⟩
  intro a hm
  exact (hnew a hm).elim Or.inl (fun hin => Or.inr ⟨(mb, len), by simp, hin⟩)

/-- Complete original-core reservation execution with its actual fresh
range retained through activation, commit and RET. The root transition
proves no-orphan mappings rather than assuming allocator call accounting. -/
theorem raw_meta_disabled_core_mapped [RlpRawPlaced] (s0 : State) (st : MallocngSt)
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
        (fun sf => ∃∗ mb : BitVec 64, ∃∗ errnoVal : BitVec 32,
          ⌜sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
            mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
            s0.mem.canMap mb len = true ∧
            (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
              InRegion mb len a) ∧
            (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
            MallocngMappedDelta 1 len s0.mem sf.mem ∧
            MallocngNoOrphanMappings (dynamicRootRegions st)
              (dynamicRootRegions (rawMetaReserveState st mb)) s0.mem sf.mem ∧
            MallocngWFInflight inflight A.base s0.brkStart s0.brk liveCost peakCost st⌝ ∗
          rawMetaReserveReturnStorage s0 (s0.sp - 80#64) A.ctx mb
            (2#64 <<< (st.ctx.metaAllocShift.toNat % 64)) st.ctx.metaAllocShift tp
            st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal len ∗
          ((A.ctx + 920#64) ↦₆₄ (-1#64)) ∗ ((A.ctx + 8#64) ↦₃₂ 1#32) ∗
          ((A.ctx + 16#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp - 16#64) 16 ∗
          rawMetaDisabledCoreRest γ A st ∗ memRegion (s0.sp - 224#64) 80))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  refine SepWP.mono
    (raw_meta_disabled_core_return s0 st inflight liveCost peakCost γ tp hInflight
      hfree hcount hpages hdisabled hpc hrun hsp htp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  apply Entails.sepExists_elim
  intro mb
  apply Entails.sepExists_elim
  intro errnoVal
  apply Entails.pure_left
  rintro ⟨hx0, hne, halign, hfit, hfresh, hnew, hdisj, hwf⟩
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
  apply Entails.sepExists_right mb
  apply Entails.sepExists_right errnoVal
  exact Entails.pure_right ⟨hx0, hne, halign, hfit, hfresh, hnew, hdisj,
    raw_meta_reserve_mapped_delta hnew,
    raw_meta_reserve_no_orphan st mb havail hfit hnew, hwf⟩ (Entails.refl _)

end CaseStudies.AlloyRlp.Proofs.Raw
