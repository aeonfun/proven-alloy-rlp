module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaCallerFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The only old mapped bytes that metadata allocation may promote belong
 to an original metadata reserve page; their total length is at most one page. -/
def RawMetaUpgrade (st : MallocngSt) (s0 sf : State) : Prop :=
  ∃ ivs : List (BitVec 64 × Nat), HeapRwUpgrade s0.mem sf.mem ivs ∧
    (∀ r ∈ ivs, r ∈ dynamicRootRegions st) ∧ (ivs.map Prod.snd).sum ≤ 4096

theorem raw_meta_upgrade_empty (st : MallocngSt) {s0 sf : State}
    (h : HeapRwUpgrade s0.mem sf.mem []) : RawMetaUpgrade st s0 sf :=
  ⟨[], h, by simp, by simp⟩

/-- Physical/virtual shortage at an actual metadata allocation, retaining
 the sharper physical conservation and old-mapping promotion facts. -/
def RawMetaOom (s0 sf : State) (peakCount : Nat) : Prop :=
  physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
    (∃ sz : Nat, sz ≤ allocMetaPlacedByteBound peakCount ∧
      (sf.physMemAvail < sz ∨ ¬ MallocngHasGap sf.mem sz)) ∧
    sf.physMemAvail = s0.physMemAvail

/-- All normal metadata caller facts, with the entire original caller
 stack/runtime and next core. Accepted brk's fresh token stays explicit. -/
def rawMetaInitializedStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ∃∗ st' : MallocngSt, ∃∗ m : BitVec 64,
    ⌜sf.readReg64 .x0 = m ∧ RawMetaCallerFields st st' m peakCount ∧
      MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') s0.mem sf.mem ∧
      MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) s0.mem sf.mem ∧
      RawMetaUpgrade st s0 sf⌝ ∗
    (m ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
      s0.brkStart sf.brk liveCost peakCost st' ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224 ∗
    (if sf.brk = s0.brk then emp else memMapped s0.brk 4096)

def rawMetaReturnStable [RlpRawPlaced] (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    physPlusRw s0 ≤ physPlusRw sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Exhaustive initialized metadata allocation over the actual code. All
 fast/slow branch guards are discharged internally from the original core.
 This supplies one result to malloc, without an allocation-success premise. -/
theorem raw_meta_initialized_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hCount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224)
      (sepPostState (rawMetaReturnStable s0)
        (fun sf => rawMetaInitializedStorage s0 sf st inflight liveCost peakCost peakCount γ tp))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
  refine SepWP.with_sat fun ⟨R_sat, hmSat⟩ => ?_
  have hmMaps : s0.mem ⊨ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗
      (MallocngLiveAuth γ st.liveMap ∗
        ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) ∗
        (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
        MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗
        ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
        ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224 ∗ R_sat) := by
    apply Satisfies.of_entails hmSat
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun _ => by sep_entail
  have hpre : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) ⊢
    ⌜MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun hwf =>
      Entails.pure_right hwf (Entails.pure_right hwf (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  by_cases hfast : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64
  · refine SepWP.mono (raw_meta_fast_core_return s0 st inflight liveCost peakCost γ tp
      hfast hpc hrun hsp hcl) ?_ (by
        intro sf R _ hm
        simp only [satisfies_pure_sepConj] at hm
        exact hm.1.elim)
    intro sf Q _ _ ⟨hp, hQ⟩
    rcases hp with ⟨hspF, hcs, hproc, hbrk, _, _, hpot, hup, hclF⟩
    refine ⟨⟨hspF, hcs, hproc, Nat.le_of_eq hpot.symm, hclF⟩, Entails.trans hQ ?_⟩
    unfold rawMetaFastCoreStorage
    apply Entails.sepExists_elim
    intro st'
    apply Entails.sepExists_elim
    intro m
    apply Entails.pure_left
    rintro ⟨hx0, hf, hno, hd⟩
    unfold rawMetaInitializedStorage
    apply Entails.sepExists_right st'
    apply Entails.sepExists_right m
    apply Entails.pure_right ⟨hx0, raw_meta_fast_caller_fields peakCount hf, hno,
      MallocngMappedDelta.mono (by decide) (Nat.zero_le _) hd,
      raw_meta_upgrade_empty st hup⟩
    rw [ite_eq_left hbrk, sepConj_emp]
    exact Entails.refl _
  · have hfree : st.freeMetas = [] := by simpa using (not_or.mp hfast).1
    have hbumpCount : st.ctx.availMetaCount = 0#64 := by simpa using (not_or.mp hfast).2
    have hbump : st.bumpMetas = [] :=
      (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
        rw [hbumpCount] at hpos
        exact absurd hpos (by decide)
    by_cases hpages : st.ctx.availMetaAreaCount = 0#64
    · have havail : st.availMetaPages = [] := by rw [hwf.guard_avail_wf.2.2.1, hpages]; rfl
      obtain ⟨_, _, _, _, hbound⟩ :=
        raw_meta_reserve_envelope hwf hInflight hfree hbump havail hCount
      have hoom {sf : State}
          (h : physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
            (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem
              (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) ∧ sf.physMemAvail = s0.physMemAvail) :
          RawMetaOom s0 sf peakCount := by
        refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
        rcases h.2.2.1 with hs | hg
        · exact ⟨4096, by unfold allocMetaPlacedByteBound; omega, Or.inl hs⟩
        · exact ⟨_, by omega, Or.inr hg⟩
      by_cases hdisabled : st.ctx.brk = -1#64
      · refine SepWP.mono (raw_meta_disabled_core_resealed s0 st inflight liveCost peakCost γ tp
          hInflight hfree hbumpCount hpages hdisabled hpc hrun hsp htp hcl) ?_ (by
            intro sf R _ hm
            rw [satisfies_pure_sepConj] at hm ⊢
            exact ⟨hoom hm.1, hm.2⟩)
        intro sf Q _ _ ⟨⟨hspF, hcs, hproc, hbrk, hpot, hup, hclF⟩, hQ⟩
        refine ⟨⟨hspF, hcs, hproc, hpot, hclF⟩, Entails.trans hQ ?_⟩
        apply Entails.sepExists_elim
        intro mb
        apply Entails.pure_left
        rintro ⟨hx0, hne, halign, hfit, _, _, hdisj, hd, hno⟩
        unfold rawMetaInitializedStorage
        apply Entails.sepExists_right (rawMetaReserveState st mb)
        apply Entails.sepExists_right (mb + 4096#64 + 24#64)
        apply Entails.pure_right ⟨hx0, raw_meta_reserve_caller_fields hwf hInflight hinit
          hfree hbump hpages hdisabled hCount hne halign hfit hdisj,
          hno, MallocngMappedDelta.mono (Nat.le_refl _) (by omega) hd,
          raw_meta_upgrade_empty st hup⟩
        rw [ite_eq_left hbrk, sepConj_emp]
        exact Entails.refl _
      · refine SepWP.mono (raw_meta_enabled_core_resealed s0 st inflight liveCost peakCost γ tp
          hInflight hinit hfree hbumpCount hpages hdisabled hpc hrun hsp htp hcl) ?_ (by
            intro sf R _ hm
            rw [satisfies_pure_sepConj] at hm ⊢
            exact ⟨hoom hm.1, hm.2⟩)
        intro sf Q _ _ ⟨⟨hspF, hcs, hproc, hpot, hup, hclF⟩, hQ⟩
        refine ⟨⟨hspF, hcs, hproc, hpot, hclF⟩, Entails.trans hQ ?_⟩
        dsimp only
        by_cases hbrk : sf.brk = s0.brk
        · rw [ite_eq_left hbrk]
          unfold rawMetaEnabledMmapSealed
          apply Entails.sepExists_elim
          intro mb
          apply Entails.pure_left
          rintro ⟨_, hx0, hne, halign, hfit, hfresh, hd, hno⟩
          let stFail := { st with ctx := { st.ctx with brk := -1#64 } }
          have hwfFail : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
              s0.brkStart s0.brk liveCost peakCost stFail := (brk_fail_wf hwf hinit).1
          have hfields := raw_meta_reserve_caller_fields hwfFail hInflight hinit hfree hbump
            hpages rfl hCount hne halign hfit
          have hdisj : ∀ r ∈ dynamicRootRegions st,
              DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) := by
            -- Freshness is proved by mmap. Recover the original core maps
            -- from its retained spatial satisfiability below.
            exact disjoint_dynamicRootRegions_of_canMap hwf hfresh halign
              (by have := Nat.one_le_two_pow (n := st.ctx.metaAllocShift.toNat)
                  rw [Nat.pow_succ]; omega) hfit hmMaps
          have hf : RawMetaCallerFields st (rawMetaReserveState stFail mb)
              (mb + 4096#64 + 24#64) peakCount := by
            obtain ⟨hslot, hr, hg, ha, hl, hc, hm, hac, hu, hun, hb, hs, hgb⟩ := hfields hdisj
            exact ⟨hslot, hr, hg, ha, hl, hc, hm, hac, hu, hun, hb, hs, hgb⟩
          unfold rawMetaInitializedStorage
          apply Entails.sepExists_right (rawMetaReserveState stFail mb)
          apply Entails.sepExists_right (mb + 4096#64 + 24#64)
          apply Entails.pure_right ⟨hx0, hf, hno,
            MallocngMappedDelta.mono (Nat.le_refl _) (by omega) hd,
            raw_meta_upgrade_empty st hup⟩
          rw [ite_eq_left hbrk, sepConj_emp]
          exact Entails.refl _
        · rw [ite_eq_right hbrk]
          unfold rawMetaEnabledBrkSealed
          apply Entails.pure_left
          rintro ⟨hbrkF, hx0, hfit, hfresh, hd, hno⟩
          have hdisj := disjoint_dynamicRootRegions_of_canMap hwf hfresh
            (Nat.dvd_of_mod_eq_zero hwf.brk_bounds.2.2.1) (by decide) hfit hmMaps
          have hfit' : (s0.brk + 4096#64).toNat ≤ 2^48 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hfit
          unfold rawMetaInitializedStorage
          apply Entails.sepExists_right (rawMetaBrkState st s0.brk)
          apply Entails.sepExists_right (s0.brk + 24#64)
          apply Entails.pure_right ⟨hx0, raw_meta_brk_caller_fields hwf hInflight hinit
            hfree hbump hdisabled hCount hfit' hdisj, hno,
            MallocngMappedDelta.mono (Nat.le_refl _) (by unfold allocMetaPlacedByteBound; omega) hd,
            raw_meta_upgrade_empty st hup⟩
          rw [ite_eq_right hbrk]
          exact Entails.refl _
    · refine SepWP.mono (raw_meta_available_core_return s0 st inflight liveCost peakCost γ tp
        hInflight hfree hbumpCount hpages hpc hrun hsp hcl) ?_ (by
          intro sf R _ hm
          rw [satisfies_pure_sepConj] at hm ⊢
          exact ⟨⟨hm.1.1, hm.1.2.2.2.2, ⟨4096,
            by unfold allocMetaPlacedByteBound; omega, Or.inl hm.1.2.2.2.1⟩, hm.1.2.2.1⟩, hm.2⟩)
      intro sf Q _ _ ⟨⟨hx0, hspF, hcs, hproc, hbrk, hpot, hup, hclF, hd, hno⟩, hQ⟩
      refine ⟨⟨hspF, hcs, hproc, hpot, hclF⟩, Entails.trans hQ ?_⟩
      unfold rawMetaInitializedStorage
      apply Entails.sepExists_right (rawMetaAvailableState st s0.brkStart s0.brk)
      apply Entails.sepExists_right (st.ctx.availMetaAreas + 24#64)
      have hroot : (st.ctx.availMetaAreas, 4096) ∈ dynamicRootRegions st := by
        have hn : 0 < st.ctx.availMetaAreaCount.toNat :=
          Nat.pos_of_ne_zero fun hz => hpages (BitVec.eq_of_toNat_eq hz)
        have ha : st.ctx.availMetaAreas ∈ st.availMetaPages := by
          rw [hwf.guard_avail_wf.2.2.1]
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr hn, by simp⟩
        unfold dynamicRootRegions
        simp only [List.mem_append]
        exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, ha, rfl⟩))
      apply Entails.pure_right ⟨hx0, raw_meta_available_caller_fields hwf hInflight hinit
        hfree hbump hpages hCount, hno,
        MallocngMappedDelta.mono (by decide) (Nat.zero_le _) hd,
        ⟨[(st.ctx.availMetaAreas, 4096)], hup, by simpa using hroot, by simp⟩⟩
      rw [ite_eq_left hbrk, sepConj_emp]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
