module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeInitCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete actual large branch through mapping, sequence/reset, metadata
and concrete group initialization to the common malloc join. Exact current
roots now include the user mapping, so no pending interval remains. -/
theorem tierCAllocatorVm_malloc_large_join [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat) (errno : BitVec 32)
    (hgt : 131051 < req) (hreq : req ≤ tierCFundingMaxRequest n)
    (hx20 : (s0.readReg64 .x20).toNat = req)
    (hw : MallocngWFInflight 0 (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := pageAlignUp (req + 20)
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 416#64) s0
      (stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        MallocngCoreStInflightA 0 γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => ∃ (mb : BitVec 64) (after : MallocngSt),
        MallocngWFInflight 1 (nestedMpl.base 20) brkStart sf.brk b.liveCost b.peakCost after ∧
        after.reservedMetas = [] ∧ totalLiveCount after = totalLiveCount st ∧
        after.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 ∧
        after.groups = mkLargeGroup (sf.readReg64 .x22) mb len :: st.groups ∧
        after.liveMap = st.liveMap ∧
        ((mkLargeGroup (sf.readReg64 .x22) mb len).isMmapped = true →
          ∀ a, InRegion ((mkLargeGroup (sf.readReg64 .x22) mb len).slotStart 0)
            (mkLargeGroup (sf.readReg64 .x22) mb len).stride a → after.byteVal a = 0#8) ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧ MallocImplUntouchedCS s0 sf ∧
        sf.readReg64 .x0 = nestedMpl.ρ "__malloc_lock" ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 (st.ctx.mmapCounter + 1#32) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x23 = 0#64 ∧
        mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (h.staticIvs ++ dynamicRootRegions after) a) ∧
        HeapRwUpgrade s0.mem sf.mem ivs ∧
        MallocngNoOrphanMappings ivs (dynamicRootRegions after) s0.mem sf.mem ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          MallocngCoreStInflightA 1 γ A brkStart sf.brk b.liveCost b.peakCost after ∗
          ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := pageAlignUp (req + 20)
  have hmeta := tierCAllocatorVm_malloc_large_meta h n sInit s0 0 γ brkStart b ivs st req errno
    hreq hx20 hw hi (by decide) hbrkStart hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCLargePl27.base + 580#64) hcl
  refine SepWP.seq hmeta ?_
  intro sm Q hpcm hrunm hp
  apply SepWP.done hpcm hrunm
  intro hclm
  rcases hp with ⟨prepared, mb, ivsf, pending, Qmeta, hspp, hprocp, hbrkp, hcsp,
    h19p, h20p, h24p, h25p, hne, _hneg, hal, hfit, hpermP, hpost, _, _, hconsM,
    _hcovM, _hmapM, hstepM, he⟩
  apply SepWP.weaken_pre he
  rcases hpost with ⟨mid, hstable, hivsf, hmetaBound, hgroups, hlive, hreserved,
    hspm, hcsm, hprocm, _hconsm, hupM, hnoM, hem⟩
  apply SepWP.weaken_pre (sepConj_mono_left hem)
  apply SepWP.with_sat
  rintro ⟨R, hm⟩
  have hmCore : sm.mem ⊨ MallocngCoreStInflightA 1 γ A brkStart sm.brk b.liveCost b.peakCost mid ∗
      (stackFrame s0 144 ∗ ((sm.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
        ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗ R) :=
    Satisfies.of_entails hm (by
      simp only [stackFrame, arm64_norm, hspp, hprocp.2.2.1]
      sep_entail)
  have hwM := Satisfies.of_sep_left hmCore
  simp only [MallocngCoreStInflightA, satisfies_pure_sepConj] at hwM
  have hwMid : MallocngWFInflight 1 (nestedMpl.base 20) brkStart sm.brk b.liveCost b.peakCost mid := hwM.1
  have hres0 : st.reservedMetas = [] := by
    have hh := hw.inflight_wf
    cases hr : st.reservedMetas with
    | nil => rfl
    | cons _ _ => rw [hr] at hh; simp at hh
  have hresM : mid.reservedMetas = [sm.readReg64 .x0] := by
    rw [hreserved]
    unfold tierCAllocatorAfterSeq
    split <;> simp only [hres0]
  have hraw : MmapNewInRegion mb len s0.mem prepared.mem := by
    intro a hmappedP
    rw [hpermP, Memory.perm_mapZero] at hmappedP
    split at hmappedP
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inr hc.1
    · exact Or.inl hmappedP
  have h19m : sm.readReg64 .x19 = mb := hcsm.readReg64_x19.trans h19p
  have h20m : sm.readReg64 .x20 = BitVec.ofNat 64 req := hcsm.readReg64_x20.trans h20p
  have h24m : sm.readReg64 .x24 = pageOf (nestedMpl.ρ "__malloc_lock") := hcsm.readReg64_x24.trans h24p
  have h25m : sm.readReg64 .x25 = pageOf (nestedMpl.ρ "__malloc_context") := hcsm.readReg64_x25.trans h25p
  have hinit := tierCAllocatorVm_malloc_large_init_core s0 sm prepared.mem γ brkStart b ivs mid
    (sm.readReg64 .x0) mb req hwMid hresM hgt (Nat.le_trans hreq hf.1)
    hne hal hfit hraw hnoM hpcm hrunm rfl h19m h20m h24m h25m
  have hinit' := SepWP.of_sameHooks
    (P := tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
    (Q := tierCLargeInitPC27.rebase tierCLargeInitPl27.base (fun _ => none))
    (by intro pc; simp only [tierCLargePC27, tierCLargeInitPC27,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 27 (by decide)).of_base_code rfl rfl) hinit
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hinit'
    (F := stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
      ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ?_)
  · simp only [stackFrame, arm64_norm, hspp, hprocp.2.2.1]
    sep_entail
  · intro sf Qf hpcf hrunf ⟨hspf, hbrkf, hpermf, hphysf, hprocf, hcsf,
      h0f, h19f, h20f, h21f, h22f, h23f, hresf, hcountf, hzero, hnoFinal, hef⟩
    apply SepWP.weaken_pre (sepConj_mono_left hef)
    apply SepWP.with_sat
    rintro ⟨Rf, hmf⟩
    let after := mkLargeGroupSt mid (sm.readReg64 .x0) mb len
    have hwf := Satisfies.of_sep_left (Satisfies.of_sep_left hmf)
    simp only [MallocngCoreStInflightA, satisfies_pure_sepConj] at hwf
    have hconsf : physPlusRw sf = physPlusRw sInit := by
      unfold physPlusRw at hconsM ⊢
      rw [hphysf, rwBytes_congr (congrFun hpermf)]
      exact hconsM
    have hup : HeapRwUpgrade s0.mem sf.mem ivs := by
      have hupP := tierCAllocatorVm_mmapRw_upgrade hpermP ivs
      intro a hold hrw
      have hmP : (prepared.mem.perm a).mapped = true := by
        rw [hpermP, Memory.perm_mapZero]
        split
        · rfl
        · exact hold
      have hrwM : sm.mem.perm a = Perm.rw := by rw [← hpermf]; exact hrw
      rcases hupM a hmP hrwM with hp | hi
      · exact hupP a hold hp
      · exact Or.inr hi
    have hcoverf := (heap_physical_post sInit s0 sf ivs (dynamicRootRegions after)
      hconserve hcover hup hnoFinal (by
        unfold physPlusRw at hconsM ⊢
        rw [hphysf, rwBytes_congr (congrFun hpermf)]
        exact hconsM.trans hconserve.symm)).2
    have hmapf : ∀ a, (sf.mem.perm a).mapped = true →
        MallocngInIntervals (h.staticIvs ++ dynamicRootRegions after) a := by
      intro a hmFinal
      by_cases hold : (s0.mem.perm a).mapped = true
      · obtain ⟨iv, hiv, hin⟩ := hmapped a hold
        rcases List.mem_append.mp hiv with hs | hd
        · exact ⟨iv, List.mem_append_left _ hs, hin⟩
        · obtain ⟨iv', hiv', hin'⟩ := hnoFinal a hmFinal (Or.inr ⟨iv, hd, hin⟩)
          exact ⟨iv', List.mem_append_right _ hiv', hin'⟩
      · obtain ⟨iv, hiv, hin⟩ := hnoFinal a hmFinal (Or.inl (Bool.eq_false_iff.mpr hold))
        exact ⟨iv, List.mem_append_right _ hiv, hin⟩
    have hcountMid : totalLiveCount mid = totalLiveCount st := by
      unfold totalLiveCount
      rw [hgroups]
      unfold tierCAllocatorAfterSeq
      split <;> rfl
    have hprocP : MallocngProcPreserved prepared sm := hprocm
    have hprocAll := procPres_trans (procPres_trans hprocp hprocP) hprocf
    have hcsP : MallocImplUntouchedCS prepared sm :=
      ⟨hcsm.readReg64_x26, hcsm.readReg64_x27, hcsm.readReg64_x28, hcsm.vregs⟩
    have hcsAll : MallocImplUntouchedCS s0 sf :=
      ⟨hcsf.1.trans (hcsP.1.trans hcsp.1), hcsf.2.1.trans (hcsP.2.1.trans hcsp.2.1),
        hcsf.2.2.1.trans (hcsP.2.2.1.trans hcsp.2.2.1),
        hcsf.2.2.2.trans (hcsP.2.2.2.trans hcsp.2.2.2)⟩
    apply SepWP.done hpcf hrunf
    refine ⟨mb, after, hwf.1, hresf, hcountf.trans hcountMid, hmetaBound, ?_, ?_, ?_,
      hspf.trans (hspm.trans hspp), hprocAll, hcsAll, h0f, ?_, h20f, h21f, h23f,
      hne, hal, hfit, hconsf, hcoverf, hmapf, hup, hnoFinal, by omega, ?_⟩
    · dsimp only [after, mkLargeGroupSt]
      rw [h22f, hgroups]
      unfold tierCAllocatorAfterSeq
      split <;> rfl
    · dsimp only [after, mkLargeGroupSt]
      rw [hlive]
      unfold tierCAllocatorAfterSeq
      split <;> rfl
    · simpa only [h22f] using hzero
    · rw [h19f, hstable.mmapCounter]
      unfold tierCAllocatorAfterSeq
      split <;> rfl
    · dsimp only [after, A, len]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
