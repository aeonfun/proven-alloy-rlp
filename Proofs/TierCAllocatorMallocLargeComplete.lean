module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocJoinFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The entire actual large branch from +480 through real mapping, every
metadata path, group absorption, shared enframe, restored ABI and RET. Saved
entry state/ownership are the internal obligations of the original prologue.
Reviewed resources discharge genuine local OOM without an allocator premise. -/
theorem tierCAllocatorVm_malloc_large_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat)
    (hgt : 131051 < req) (hreq : req ≤ tierCFundingMaxRequest n)
    (hx20 : (s0.readReg64 .x20).toNat = req)
    (hw : MallocngWFInflight 0 (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htpSaved : saved.tpidrEl0 = tp) (hbrkSaved : saved.brkStart = brkStart)
    (hframe : s0.sp = saved.sp - 80#64) (hspSaved : saved.spAligned = true)
    (hprocSaved : MallocngProcPreserved saved s0) (hcsSaved : MallocImplUntouchedCS saved s0)
    (hpermSaved : s0.mem.perm = saved.mem.perm)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA A ∗
        MallocngCoreStInflightA 0 γ A brkStart s0.brk b.liveCost b.peakCost st ∗ MallocngRuntime A tp)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        HeapRwUpgrade s0.mem sf.mem ivs ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req saved sf roots)) := by
  dsimp only
  let A := tierCEnframeStoreAddrs
  have htp : s0.tpidrEl0 = tp := hprocSaved.2.2.1.trans htpSaved
  have hbrkS : s0.brkStart = brkStart := hprocSaved.2.2.2.1.trans hbrkSaved
  have hstack : stackFrameAt (saved.sp - 80#64) 624 =
      stackFrame s0 144 ∗ stackFrameAt (s0.sp - 144#64) 480 := by
    rw [← hframe]
    change stackFrameAt s0.sp (144 + 480) = _
    rw [stackFrameAt_split s0.sp 144 480 (by decide), stackFrameAt_eq_memRegion s0.sp 144 (by decide)]
  simp only [MallocngRuntime, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errno
  have hlarge := tierCAllocatorVm_malloc_large_join h n sInit s0 γ brkStart b ivs st req errno
    hgt hreq hx20 hw hi hbrkS hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCLargePl27.base + 416#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hlarge
    (F := MallocImplSavedRegs saved (saved.sp - 80#64) ∗
      stackFrameAt (s0.sp - 144#64) 480 ∗ MallocngRoTablesA A) ?_)
  · rw [hstack]
    simp only [htp]
    sep_entail
  · intro sm Q hpcm hrunm hp
    apply SepWP.done hpcm hrunm
    intro hclm
    rcases hp with ⟨mb, after, hwAfter, hres, hcnt, hmetaBound, hgroups, _hlive,
      hzero, hspm, hprocm, hcsm, h0, h19, h20, h21, h23, _hne, _hal, _hfit,
      hcons, hcov, hmap, hup, hno, hstep, he⟩
    apply SepWP.weaken_pre (sepConj_mono_left he)
    let g := mkLargeGroup (sm.readReg64 .x22) mb (pageAlignUp (req + 20))
    have hg : g ∈ after.groups := by rw [hgroups]; exact List.mem_cons_self
    have hmeta : after.metaAreas.length ≤
        1 + (88 + 8 * (mallocngAllocBudget true req b).peakCount) / 101 := by
      have hle : b.peakCount ≤ (mallocngAllocBudget true req b).peakCount := by
        dsimp [mallocngAllocBudget]; omega
      have hdiv : (88 + 8 * b.peakCount) / 101 ≤
          (88 + 8 * (mallocngAllocBudget true req b).peakCount) / 101 :=
        Nat.div_le_div_right (by omega)
      omega
    have hgrp : Cost.GroupsGrpBound ((mallocngAllocBudget true req b).peakCount + 6) after.groups := by
      have hold := hi.2.2.2.2.2.mono (V := (mallocngAllocBudget true req b).peakCount + 6)
        (by dsimp [mallocngAllocBudget]; omega)
      rw [hgroups]
      exact Cost.GroupsGrpBound.cons hold fun _ hs => absurd hs (by dsimp only [mkLargeGroup]; decide)
    have hnoSaved : MallocngNoOrphanMappings ivs (dynamicRootRegions after) saved.mem sm.mem :=
      mallocngNoOrphanMappings_congr_perm rfl rfl hpermSaved rfl hno
    have hcsAll : MallocImplUntouchedCS saved sm :=
      ⟨hcsm.1.trans hcsSaved.1, hcsm.2.1.trans hcsSaved.2.1,
        hcsm.2.2.1.trans hcsSaved.2.2.1, hcsm.2.2.2.trans hcsSaved.2.2.2⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hfitNew, hmapBound, _⟩ :=
      large_mmap_len_bounds (peakCount := b.peakCount) hgt (Nat.le_trans hreq hf.1)
    have hround : pageAlignUp (req + 20) ≤ req + 4115 := by
      unfold pageAlignUp PAGE_SIZE
      omega
    have htail := tierCAllocatorVm_malloc_join_finish_roots (γ := γ) (s0 := saved) (s := sm) (g := g) (idx := 0)
      hclm hi hcnt hmeta hgrp hnoSaved hwAfter hres hg (by simp [g, mkLargeGroup]) (by rfl)
      (Nat.le_trans hreq hf.1) (hfitNew _ _)
      (fun ⟨_, hh⟩ => by dsimp only [g, mkLargeGroup] at hh; omega)
      (fun hh => by dsimp only [g, mkLargeGroup] at hh; omega)
      (fun hh => by dsimp only [g, mkLargeGroup] at hh; omega)
      (fun _ => hmapBound)
      (fun _ => by dsimp only [g, mkLargeGroup]; have := pageAlignUp_dvd (req + 20); omega)
      hzero htpSaved hbrkSaved hpcm hrunm (hspm.trans hframe)
      (by simpa only [State.spAligned, beq_iff_eq] using hspSaved)
      (procPres_trans hprocSaved hprocm) hcsAll h0 h19 h20 h21 rfl h23
    refine SepWP.weaken_pre ?_ (SepWP.mono htail ?_ (by wp_close_oom_default))
    · rw [hstack]
      simp only [MallocngRuntime, htp, sepExists_sepConj_left, sepExists_sepConj_right]
      refine Entails.sepExists_right errno ?_
      sep_entail
    · intro sf Qf hpcf hrunf ⟨hspf, _hbrkf, hpermf, hphysf, hprocf, hcsf, hef⟩
      refine ⟨dynamicRootRegions after, hspf, hcsf, hprocf, ?_, ?_, by omega, ?_, ?_, hef⟩
      · unfold physPlusRw at hcons ⊢
        rw [hphysf, rwBytes_congr (congrFun hpermf)]
        exact hcons
      · intro a hm hrw
        exact hup a hm (by rw [← hpermf]; exact hrw)
      · intro a ha
        exact hcov a (by rw [← hpermf]; exact ha)
      · intro a ha
        exact hmap a (by rw [← hpermf]; exact ha)


/-- Original large interface as a projection of its exact current-resource result. -/
theorem tierCAllocatorVm_malloc_large_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat)
    (hgt : 131051 < req) (hreq : req ≤ tierCFundingMaxRequest n)
    (hx20 : (s0.readReg64 .x20).toNat = req)
    (hw : MallocngWFInflight 0 (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htpSaved : saved.tpidrEl0 = tp) (hbrkSaved : saved.brkStart = brkStart)
    (hframe : s0.sp = saved.sp - 80#64) (hspSaved : saved.spAligned = true)
    (hprocSaved : MallocngProcPreserved saved s0) (hcsSaved : MallocImplUntouchedCS saved s0)
    (hpermSaved : s0.mem.perm = saved.mem.perm)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA A ∗
        MallocngCoreStInflightA 0 γ A brkStart s0.brk b.liveCost b.peakCost st ∗ MallocngRuntime A tp)
      (fun sf Q => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        HeapRwUpgrade s0.mem sf.mem ivs ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req saved sf)) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_large_resources h n sInit saved s0 γ tp brkStart b ivs st req hgt hreq hx20 hw hi htpSaved hbrkSaved hframe hspSaved hprocSaved hcsSaved hpermSaved hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hUp, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hUp, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
