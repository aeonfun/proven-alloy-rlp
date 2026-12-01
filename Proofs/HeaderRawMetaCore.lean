module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitialized

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One metadata result for lazy and initialized callers. The complete
fresh brk token remains beside the next core; mmap tokens are absorbed. -/
def rawMetaCoreStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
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
    (if sf.brk = s0.brk then emp else
      memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))

/-- The initialized specialization retains exactly the previously proved
storage, without weakening any field or dropping the brk token. -/
theorem raw_meta_core_storage_initialized [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hinit : st.ctx.initDone = 1#32) :
    rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp =
      rawMetaInitializedStorage s0 sf st inflight liveCost peakCost peakCount γ tp := by
  simp only [rawMetaCoreStorage, rawMetaInitializedStorage, hinit, BitVec.reduceEq, ite_false]

/-- A two-page initial reservation is exactly covered by its metadata
page and guard; modular arithmetic and both endpoints are included. -/
theorem raw_meta_initial_page_cover (b a : BitVec 64) (h : InRegion b 8192 a) :
    MallocngInIntervals [(b + 4096#64, 4096), (b, 4096)] a := by
  have hs := (IsBlock.inRegion_append (a := b) (n := 4096) (k := 4096)
    (x := a) rfl (by decide)).1.mp h
  rcases hs with hg | hm
  · exact ⟨(b, 4096), by simp, hg⟩
  · exact ⟨(b + 4096#64, 4096), by simp, hm⟩

/-- Complete metadata allocation over real instructions, starting from
arbitrary original inflight core ownership. Initialization and every list,
bump, reservation and brk branch are selected internally. -/
theorem raw_meta_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224)
      (sepPostState (rawMetaReturnStable s0)
        (fun sf => rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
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
  rcases hwf.initDone_wf with hzero | hinit
  · obtain ⟨_, hma, _, hguard, _, havail, _, _, _, hgroups, _, hbrk0⟩ :=
      hwf.initZero_wf hzero
    have hroots : dynamicRootRegions st = [] := by
      simp only [dynamicRootRegions, hma, hguard, havail, hgroups, List.map_nil,
        List.filter_nil, List.append_nil]
    refine SepWP.mono (raw_meta_lazy_core_resealed s0 st inflight liveCost peakCost γ tp
      hInflight hzero hpc hrun hsp htp hcl) ?_ (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        obtain ⟨⟨hpot, hup, hs, hphys⟩, hR⟩ := hm
        exact ⟨⟨hpot, hup, ⟨8192, by unfold allocMetaPlacedByteBound; omega, hs⟩, hphys⟩, hR⟩)
    intro sf Q _ _ ⟨⟨hspF, hcs, hproc, hpot, hup, hclF, hmap⟩, hQ⟩
    refine ⟨⟨hspF, hcs, hproc, hpot, hclF⟩, Entails.trans hQ ?_⟩
    dsimp only
    by_cases hsame : sf.brk = s0.brk
    · rw [ite_eq_left hsame]
      unfold rawLazyMmapSealed
      apply Entails.sepExists_elim
      intro mb
      apply Entails.sepExists_elim
      intro sec
      apply Entails.pure_left
      rintro ⟨hx0, hne, halign, hfit⟩
      have hbase : sf.readReg64 .x0 - 4120#64 = mb := by rw [hx0]; bv_arith
      have hcover : ∀ a, (sf.mem.perm a).mapped = true →
          (s0.mem.perm a).mapped = true ∨ InRegion mb 8192 a := by
        simpa only [RawMetaInitialMapping, ite_eq_left hsame, hbase] using hmap
      have hd := raw_meta_reserve_mapped_delta hcover
      have hno : MallocngNoOrphanMappings (dynamicRootRegions st)
          (dynamicRootRegions (rawLazyMmapState st mb sec)) s0.mem sf.mem := by
        intro a hm hs
        rcases hs with hn | hold
        · rcases hcover a hm with hfalse | hin
          · rw [hfalse] at hn; contradiction
          · have hr := raw_meta_initial_page_cover mb a hin
            simpa only [dynamicRootRegions, rawLazyMmapState, hguard, hgroups,
              List.map_cons, List.map_nil, List.filter_nil, List.nil_append,
              List.append_nil, List.cons_append] using hr
        · rw [hroots] at hold
          simp only [MallocngInIntervals, List.not_mem_nil, false_and, exists_false] at hold
      unfold rawMetaCoreStorage
      apply Entails.sepExists_right (rawLazyMmapState st mb sec)
      apply Entails.sepExists_right (mb + 4096#64 + 24#64)
      apply Entails.pure_right ⟨hx0, raw_meta_lazy_mmap_caller_fields hwf hInflight hzero
        hne halign hfit peakCount, hno,
        MallocngMappedDelta.mono (Nat.le_refl _) (by unfold allocMetaPlacedByteBound; omega) hd,
        raw_meta_upgrade_empty st hup⟩
      rw [ite_eq_left hsame, sepConj_emp]
      exact Entails.refl _
    · rw [ite_eq_right hsame]
      unfold rawLazyBrkSealed
      apply Entails.sepExists_elim
      intro sec
      apply Entails.pure_left
      rintro ⟨hx0, hbrkF, hfit⟩
      have hcover : ∀ a, (sf.mem.perm a).mapped = true →
          (s0.mem.perm a).mapped = true ∨ InRegion s0.brk 8192 a := by
        simpa only [RawMetaInitialMapping, ite_eq_right hsame] using hmap
      have hd := raw_meta_reserve_mapped_delta hcover
      have hno : MallocngNoOrphanMappings (dynamicRootRegions st)
          (dynamicRootRegions (rawLazyBrkState st s0.brkStart sec)) s0.mem sf.mem := by
        intro a hm hs
        rcases hs with hn | hold
        · rcases hcover a hm with hfalse | hin
          · rw [hfalse] at hn; contradiction
          · have hr := raw_meta_initial_page_cover s0.brkStart a (by rwa [← hbrk0])
            simpa only [dynamicRootRegions, rawLazyBrkState, havail, hgroups,
              List.map_cons, List.map_nil, List.filter_nil, List.nil_append,
              List.append_nil, List.cons_append] using hr
        · rw [hroots] at hold
          simp only [MallocngInIntervals, List.not_mem_nil, false_and, exists_false] at hold
      have hfit' : (s0.brkStart + 8192#64).toNat ≤ 2^48 := by
        rw [← hbrk0, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hfit
      unfold rawMetaCoreStorage
      apply Entails.sepExists_right (rawLazyBrkState st s0.brkStart sec)
      apply Entails.sepExists_right (s0.brkStart + 4096#64 + 24#64)
      apply Entails.pure_right ⟨hx0, raw_meta_lazy_brk_caller_fields hwf hInflight hzero
        hfit' peakCount, hno,
        MallocngMappedDelta.mono (Nat.le_refl _) (by unfold allocMetaPlacedByteBound; omega) hd,
        raw_meta_upgrade_empty st hup⟩
      rw [ite_eq_right hsame, ite_eq_left hzero, hbrk0]
      exact Entails.refl _
  · simpa only [raw_meta_core_storage_initialized s0 _ st inflight liveCost peakCost peakCount
      γ tp hinit] using raw_meta_initialized_core s0 st inflight liveCost peakCost peakCount
        γ tp hInflight hinit hCount hpc hrun hsp htp hcl

/-- Internal callable contract of the retained metadata function. This is
an execution lemma for malloc, not a change to the reviewed decoder Spec. -/
def rawMetaCoreSpec [RlpRawPlaced] (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64) : Spec Unit where
  pre := fun _ s0 => ⌜s0.tpidrEl0 = tp⌝ ∗
    MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224
  post := fun _ s0 sf => ⌜rawMetaReturnStable s0 sf⌝ ∗
    rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp
  onOom := fun _ s0 sf => ⌜RawMetaOom s0 sf peakCount⌝

/-- The actual metadata function is callable at any reviewed placement,
with arbitrary caller frame and incoming registers. Its entire proof is
machine execution; it needs no allocator-contract premise. -/
theorem raw_meta_core_ok [RlpRawPlaced] (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount) :
    subroutine_ok (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl25.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawMetaCoreSpec st inflight liveCost peakCost peakCount γ tp)) := by
  apply subroutine_ok_of_sepWP_init
  intro _ R s0 hpc hrun hm hsp
  let P := MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224
  change s0.mem ⊨ ((⌜s0.tpidrEl0 = tp⌝ ∗ P) ∗
    ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
  have he : ((⌜s0.tpidrEl0 = tp⌝ ∗ P) ∗
      ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R =
    ⌜s0.tpidrEl0 = tp⌝ ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝ ∗ (P ∗ R) := by
    ac_rfl
  rw [he, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm
  obtain ⟨htp, hcl, hm⟩ := hm
  refine ⟨P, hm, SepWP.mono (raw_meta_core_return s0 st inflight liveCost peakCost peakCount
    γ tp hInflight hCount hpc hrun hsp htp hcl) ?_⟩
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨?_, hp.1, hp.2.1⟩
  intro hmem
  exact Satisfies.mono (sepConj_mono_left (Entails.trans hQ
    (Entails.pure_right hp (Entails.refl _)))) hmem

end CaseStudies.AlloyRlp.Proofs.Raw
