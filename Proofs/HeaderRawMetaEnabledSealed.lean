module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaEnabledCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One accepted brk page joins the exact old dynamic-root cover. -/
theorem raw_meta_brk_root_cover (st : MallocngSt) (ap a : BitVec 64) :
    MallocngInIntervals (dynamicRootRegions (rawMetaBrkState st ap)) a ↔
      MallocngInIntervals (dynamicRootRegions st) a ∨ InRegion ap 4096 a := by
  have hmeta : (appendMetaArea st.metaAreas ap).map (fun ma => (ma.base, 4096)) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(ap, 4096)] := by
    calc
      _ = ((appendMetaArea st.metaAreas ap).map MetaAreaDesc.base).map
          (fun b => (b, 4096)) := by rw [List.map_map]; rfl
      _ = _ := by
        rw [(appendMetaArea_props st.metaAreas ap).1, List.map_append, List.map_map]
        rfl
  simp only [MallocngInIntervals, dynamicRootRegions, rawMetaBrkState, hmeta,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  simp only [or_and_right, exists_or, exists_eq_left]
  constructor
  · rintro ((((hm | hn) | hg) | hp) | hgroup)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    · exact Or.inr hn
    · exact Or.inl (Or.inl (Or.inl (Or.inr hg)))
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hgroup)
  · rintro ((((hm | hg) | hp) | hgroup) | hn)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
    · exact Or.inl (Or.inl (Or.inr hg))
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hgroup
    · exact Or.inl (Or.inl (Or.inl (Or.inr hn)))

theorem raw_meta_brk_no_orphan (st : MallocngSt) (ap : BitVec 64) {m0 mf : Memory}
    (hnew : ∀ a, (mf.perm a).mapped = true →
      (m0.perm a).mapped = true ∨ InRegion ap 4096 a) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (rawMetaBrkState st ap)) m0 mf := by
  intro a hm hs
  apply (raw_meta_brk_root_cover st ap a).mpr
  rcases hs with hnew0 | hold
  · rcases hnew a hm with hold | hin
    · rw [hold] at hnew0
      contradiction
    · exact Or.inr hin
  · exact Or.inl hold

/-- Accepted ordinary brk growth, with the full next core and its mapping
ownership. All mapping and ABI facts originate in actual execution. -/
def rawMetaEnabledBrkSealed [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ⌜sf.brk = entry.brk + 4096#64 ∧ sf.readReg64 .x0 = entry.brk + 24#64 ∧
    entry.brk.toNat + 4096 ≤ 2^48 ∧ entry.mem.canMap entry.brk 4096 = true ∧
    MallocngMappedDelta 1 4096 entry.mem sf.mem ∧
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (rawMetaBrkState st entry.brk)) entry.mem sf.mem⌝ ∗
  ((entry.brk + 24#64) ↦ₛ List.replicate 40 0#8) ∗
  MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
    entry.brkStart sf.brk liveCost peakCost (rawMetaBrkState st entry.brk) ∗
  MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 224 ∗
  memMapped entry.brk 4096

/-- Rejected brk growth switches to the actual mmap reservation state.
Every original resource and the entire new reservation are resealed. -/
def rawMetaEnabledMmapSealed [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
  let stFail := { st with ctx := { st.ctx with brk := -1#64 } }
  ∃∗ mb : BitVec 64,
    ⌜sf.brk = entry.brk ∧ sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
      mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
      entry.mem.canMap mb len = true ∧ MallocngMappedDelta 1 len entry.mem sf.mem ∧
      MallocngNoOrphanMappings (dynamicRootRegions st)
        (dynamicRootRegions (rawMetaReserveState stFail mb)) entry.mem sf.mem⌝ ∗
    ((mb + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
      entry.brkStart sf.brk liveCost peakCost (rawMetaReserveState stFail mb) ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 224

/-- Actual enabled-brk allocation from the original inflight core through
RET, with both normal branches fully resealed and terminal accounting
retained. The branch guards are internal to malloc, not decoder premises. -/
theorem raw_meta_enabled_core_resealed [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hcount : st.ctx.availMetaCount = 0#64)
    (hpages : st.ctx.availMetaAreaCount = 0#64) (henabled : st.ctx.brk ≠ -1#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => if sf.brk = s0.brk then
          rawMetaEnabledMmapSealed s0 sf st inflight liveCost peakCost γ tp
          else rawMetaEnabledBrkSealed s0 sf st inflight liveCost peakCost γ tp))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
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
  refine SepWP.mono (raw_meta_enabled_core_return s0 st inflight liveCost peakCost γ tp
    hInflight hinit hfree hcount hpages henabled hpc hrun hsp htp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  apply Entails.sepExists_elim
  intro errnoVal
  apply Entails.pure_left
  intro hwf
  have hbump : st.bumpMetas = [] :=
    (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
      rw [hcount] at hpos
      exact absurd hpos (by decide)
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
  unfold rawMetaGrowStorage
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro usedBrk
  cases usedBrk with
  | true =>
    simp only [ite_true, sepConj_assoc]
    apply Entails.pure_left
    rintro ⟨hbrk, hx0, hfit, hfresh, hnew⟩
    have hchange : sf.brk ≠ s0.brk := by
      rw [hbrk]
      intro he
      have hn : (s0.brk + 4096#64).toNat = s0.brk.toNat + 4096 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := congrArg BitVec.toNat he
      omega
    rw [ite_eq_right hchange]
    unfold rawMetaEnabledBrkSealed
    apply Entails.pure_right ⟨hbrk, hx0, hfit, hfresh,
      raw_meta_reserve_mapped_delta hnew, raw_meta_brk_no_orphan st s0.brk hnew⟩
    have hdisj := disjoint_dynamicRootRegions_of_canMap hwf hfresh
      (Nat.dvd_of_mod_eq_zero hwf.brk_bounds.2.2.1) (by decide) hfit hmMaps
    have hseal := raw_meta_brk_seal s0 sf st inflight liveCost peakCost γ tp errnoVal
      hwf hInflight hinit hfree hbump henabled hfit hdisj hbrk
    refine Entails.trans ?_ hseal
    have hstack : s0.sp - 80#64 - 64#64 = s0.sp - 144#64 := by bv_arith
    simp only [hstack]
    exact Entails.refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false, sepExists_sepConj_left, sepConj_assoc]
    apply Entails.sepExists_elim
    intro mb
    apply Entails.pure_left
    rintro ⟨hbrk, hx0, hfresh, hnew⟩
    rw [ite_eq_left hbrk]
    unfold rawMetaReserveReturnStorage
    simp only [sepConj_assoc]
    apply Entails.pure_left
    rintro ⟨hne, halign, hfit⟩
    let stFail := { st with ctx := { st.ctx with brk := -1#64 } }
    have hwfFail : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
        s0.brkStart s0.brk liveCost peakCost stFail := (brk_fail_wf hwf hinit).1
    have hdisj := disjoint_dynamicRootRegions_of_canMap hwf hfresh halign (by
      have := Nat.one_le_two_pow (n := st.ctx.metaAllocShift.toNat)
      rw [Nat.pow_succ]
      omega) hfit hmMaps
    have hno := raw_meta_reserve_no_orphan stFail mb (show stFail.availMetaPages = [] from havail)
      hfit hnew
    unfold rawMetaEnabledMmapSealed
    apply Entails.sepExists_right mb
    apply Entails.pure_right ⟨hbrk, hx0, hne, halign, hfit, hfresh,
      raw_meta_reserve_mapped_delta hnew, hno⟩
    have hseal := raw_meta_reserve_seal s0 sf stFail inflight liveCost peakCost γ tp mb errnoVal
      hwfFail hInflight hinit hfree hbump hpages rfl hne halign hfit hdisj hbrk
    dsimp only at hseal
    rw [show rawMetaDisabledCoreRest γ (rawAllocatorAddrs rawMpl) stFail =
      rawMetaDisabledCoreRest γ (rawAllocatorAddrs rawMpl) st from rfl] at hseal
    refine Entails.trans ?_ hseal
    unfold rawMetaReserveReturnStorage
    simp only [sepConj_assoc]
    apply Entails.pure_right ⟨hne, halign, hfit⟩
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
