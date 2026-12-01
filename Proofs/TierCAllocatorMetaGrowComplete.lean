module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkReject

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 500000
set_option Elab.async false

/-- Complete first-brk success, relative to the original metadata entry. -/
def tierCAllocatorMetaBrkReturnPost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  sf.readReg64 .x0 = s0.brk + 24#64 ∧ sf.sp = s0.sp ∧
  CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
  sf.brk = s0.brk + 4096#64 ∧
  sf.mem.perm = (s0.mem.mapZero s0.brk 4096).perm ∧
  sf.physMemAvail = s0.physMemAvail - 4096 ∧ physPlusRw sf = physPlusRw s0 ∧
  HeapRwUpgrade s0.mem sf.mem ivs ∧
  MallocngNoOrphanMappings ivs (dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk))
    s0.mem sf.mem ∧
  (Q ⊢ stackFrame s0 128 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk b.liveCost b.peakCost
      (tierCAllocatorMetaAfterBrk st s0.brk) ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))

/-- Exact rejected-growth state at original reserve dispatch. The failed
context, all current counts, complete saved frame and scratch remain owned. -/
def tierCAllocatorMetaBrkReservePost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (st : MallocngSt) (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  sf.sp = s0.sp - 80#64 ∧
  sf.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
  sf.readReg64 .x24 = 4096#64 ∧
  CalleeSavedPreserved (tierCAllocatorMetaRestored sf s0) s0 ∧
  MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
  sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
  physPlusRw sf = physPlusRw s0 ∧
  (Q ⊢ MallocngCoreStInflightA inflight γ A brkStart sf.brk b.liveCost b.peakCost
      (tierCAllocatorMetaAfterBrkReject st) ∗
    tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗ stackFrameAt (s0.sp - 80#64) 48 ∗
    memRegion (s0.sp - 16#64) 16 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))

/-- Original initialized exhausted entry, actual first-brk SVC and both
machine continuations. Success runs through full RET and concrete core
rebuild; recoverable rejection runs through the real context store to reserve.
The disjunction records those two actual PCs, plus genuine terminal OOM.
All ownership is framed throughout. No syscall-success premise is required. -/
theorem tierCAllocatorVm_meta_grow_complete [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (R : SepProp)
    (hm : s0.mem ⊨ (stackFrame s0 128 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ∗ R) :
    ∃ sf, Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sf ∧
      ((sf.pc = s0.readReg64 .lr ∧ sf.status = .Running ∧
        ∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q) ∨
       (sf.pc = tierCMetaExhaustedPl25.base + 324#64 ∧ sf.status = .Running ∧
        ∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaBrkReservePost s0 inflight γ brkStart b st sf Q) ∨
       (sf.status = .OutOfMemory ∧ sf.mem ⊨ tierCAllocatorMetaGrowthEntryOom s0 sf ∗ R)) := by
  let P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)
  have hprefix := tierCAllocatorVm_meta_grow_from_entry s0 inflight γ brkStart
    b.liveCost b.peakCost st hw hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl
  obtain ⟨sc, hsteps, hnormal | hoom⟩ := (SepWP.to_reaches_pc hprefix hm)
    ((hcl 25 (by decide)).of_base_code rfl rfl)
  · rcases hnormal with ⟨hpcc, hrunc, Qc, hmc, sm, Qcall, hstepsm, he, hg, hent⟩
    rcases he with ⟨hpcm, hrunm, hbrkm, hspm, hphysm, hpermm, hprocm,
      h20m, h21m, h22m, h24m, hcsm⟩
    rcases hg with ⟨ok, hspc, hcsc, hprocc, h0c, hbrkc, hpermc, hphysc, hconservec, hbranch⟩
    have hclc := hcl.of_keepsFrozen hsteps.keepsFrozen
    have h20c := hcsc.2.1.trans h20m
    have h21c := hcsc.2.2.1.trans h21m
    have h22c := hcsc.2.2.2.1.trans h22m
    have h24c := hcsc.2.2.2.2.2.1.trans h24m
    have hconservem : physPlusRw sm = physPlusRw s0 := by
      unfold physPlusRw
      rw [hphysm, rwBytes_congr (congrFun hpermm)]
    have hcsRestore : CalleeSavedPreserved (tierCAllocatorMetaRestored sc s0) s0 :=
      CalleeSavedPreserved.trans
        (by
          rcases tierCAllocatorMetaRestored_preserved (saved := s0) hcsc with
            ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
          exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
            g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩) hcsm
    have hmc' := Satisfies.of_entails hmc (sepConj_mono_left hent)
    cases ok with
    | true =>
      simp only [↓reduceIte] at h0c hbrkc hpermc hphysc hbranch
      obtain ⟨hfit, hmap, hdisj, hcore⟩ := hbranch
      have hspa : sc.spAligned = true := by
        simp only [State.spAligned, hspc, hspm]
        exact spAligned_sub s0.sp 80#64 hsp
      have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk
          b.liveCost b.peakCost st := by rwa [hbrkm]
      have hcall := SepWP.of_sameHooks (P := P)
        (Q := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
        (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaNextPC25,
          PlacedLib.externAt?_program_rebase_none]) rfl
        ((hclc 25 (by decide)).of_base_code rfl rfl)
        (tierCAllocatorVm_meta_brk_complete sc s0 inflight γ brkStart sm.brk
          b.liveCost b.peakCost st hwM hinflight hinit hfree hbump hneg hfit hdisj
          hbrkc hpcc hrunc hspa hclc h0c (by simpa only [hbrkm] using h22c)
          h20c (by simpa only [hbrkm] using h21c) h24c)
      have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 16#64) 16)
      have hms : sc.mem ⊨ ((MallocngCoreStInflightA inflight γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart sm.brk b.liveCost b.peakCost st ∗
          (sm.brk ↦ₛ List.replicate 4096 0#8) ∗ tierCAllocatorMetaSaved sc.sp s0 ∗
          stackFrame sc 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ∗
          memRegion (s0.sp - 16#64) 16) ∗ R := Satisfies.of_entails hmc' (by
        apply Entails.trans (sepConj_mono_left (sepConj_mono_left hcore))
        simp only [hspc, hspm, stackFrame]
        rw [stackFrameAt_eq_memRegion (s0.sp - 80#64) 48 (by decide)]
        sep_entail)
      obtain ⟨sf, htail, hret | hoom⟩ := (SepWP.to_reaches_pc hf hms) ((hclc 25 (by decide)).of_base_code rfl rfl)
      · rcases hret with ⟨hpcf, hrunf, Qf, hmf, Qr,
          ⟨⟨h0f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩, her⟩, heframe⟩
        have hpermFinal : sf.mem.perm = (s0.mem.mapZero s0.brk 4096).perm := by
          rw [hpermf, hpermc]
          funext a
          simp only [Memory.perm_mapZero, hbrkm, hpermm]
        have hconservef : physPlusRw sf = physPlusRw sc := by
          unfold physPlusRw
          rw [hphysf, rwBytes_congr (congrFun hpermf)]
        refine ⟨sf, Steps.trans hsteps htail, Or.inl ⟨hpcf, hrunf, Qf, hmf, ?_⟩⟩
        dsimp only [tierCAllocatorMetaBrkReturnPost]
        refine ⟨by simpa only [hbrkm] using h0f, ?_, ?_,
          MallocngProcPreserved.trans (MallocngProcPreserved.trans hprocm hprocc) hprocf,
          by simpa only [hbrkm] using hbrkf.trans hbrkc, hpermFinal,
          by simpa only [hphysm] using hphysf.trans hphysc,
          hconservef.trans (hconservec.trans hconservem), ?_, ?_, ?_⟩
        · rw [hspf, hspc, hspm]; bv_arith
        · have hs : CalleeSavedPreserved s0 (tierCAllocatorMetaRestored sc s0) := by
            rcases hcsRestore with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
            exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
              g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩
          exact CalleeSavedPreserved.trans hs hcsf
        · intro a hma hrw
          apply heapRwUpgrade_mapZero s0.mem s0.brk 4096 ivs a hma
          simpa only [hpermFinal] using hrw
        · rw [hi.2.2.1]
          exact tierCAllocatorMetaAfterBrk_no_orphans st s0.brk s0.mem sf.mem hpermFinal
        · apply Entails.trans heframe
          apply Entails.trans (sepConj_mono_left her)
          simp only [hspc, hspm, hbrkm, h0f, hbrkf]
          have hstack : stackFrame s0 128 =
              stackFrame sc 48 ∗ memRegion (s0.sp - 80#64) 64 ∗
                memRegion (s0.sp - 16#64) 16 := by
            simp only [stackFrame, hspc, hspm]
            rw [show s0.sp - 80#64 - 48#64 = s0.sp - 128#64 by bv_arith]
            rw [memRegion_split (s0.sp - 128#64) 48 80 (by decide)]
            rw [show s0.sp - 128#64 + 48#64 = s0.sp - 80#64 by bv_arith]
            rw [memRegion_split (s0.sp - 80#64) 64 16 (by decide)]
            rw [show s0.sp - 80#64 + 64#64 = s0.sp - 16#64 by bv_arith]
          rw [hstack]
          simp only [tierCAllocatorMetaSaved,
            show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
          cells_unfold
          simp only [sepExists_sepConj_right, sepExists_sepConj_left]
          apply Entails.sepExists_right (s0.readReg64 .fp)
          apply Entails.sepExists_right (s0.readReg64 .lr)
          apply Entails.sepExists_right (s0.readReg64 .x19)
          apply Entails.sepExists_right (s0.readReg64 .x20)
          apply Entails.sepExists_right (s0.readReg64 .x21)
          apply Entails.sepExists_right (s0.readReg64 .x22)
          apply Entails.sepExists_right (s0.readReg64 .x23)
          apply Entails.sepExists_right (s0.readReg64 .x24)
          sep_entail
      · exact False.elim (not_satisfies_false_sepConj hoom.2)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h0c hbrkc hpermc hphysc hbranch
      have hwC : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sc.brk
          b.liveCost b.peakCost st := by rwa [hbrkc, hbrkm]
      have hne : sc.readReg64 .x22 ≠ sc.readReg64 .x0 := by
        rw [h22c, h0c, hbrkm]
        bv_arith
      have hcount := (hw.brk_mode_wf.1 ⟨hinit, hneg⟩).2.2.1
      have hcall := SepWP.of_sameHooks (P := P)
        (Q := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
        (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaNextPC25,
          PlacedLib.externAt?_program_rebase_none]) rfl
        ((hclc 25 (by decide)).of_base_code rfl rfl)
        (tierCAllocatorVm_meta_brk_reject_core sc inflight γ brkStart b ivs st
          hwC hi hinit hcount hpcc hrunc hclc hne h20c)
      have hf := heapVecU8_frame hcall (F := tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
        stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      have hms : sc.mem ⊨ (MallocngCoreStInflightA inflight γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart sc.brk b.liveCost b.peakCost st ∗
          (tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
          stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) ∗ R := Satisfies.of_entails hmc' (by
        apply Entails.trans (sepConj_mono_left (sepConj_mono_left hbranch))
        rw [hbrkc]
        sep_entail)
      obtain ⟨sf, htail, hret | hoom⟩ := (SepWP.to_reaches_pc hf hms) ((hclc 25 (by decide)).of_base_code rfl rfl)
      · rcases hret with ⟨hpcf, hrunf, Qf, hmf, Qr,
          ⟨⟨_, _, _, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩, her⟩, heframe⟩
        have hpermFinal := hpermf.trans (hpermc.trans hpermm)
        have hphysFinal := hphysf.trans (hphysc.trans hphysm)
        refine ⟨sf, Steps.trans hsteps htail, Or.inr (Or.inl ⟨hpcf, hrunf, Qf, hmf, ?_⟩)⟩
        dsimp only [tierCAllocatorMetaBrkReservePost]
        refine ⟨hspf.trans (hspc.trans hspm), hcsf.2.1.trans h20c,
          hcsf.2.2.2.2.2.1.trans h24c, ?_,
          MallocngProcPreserved.trans (MallocngProcPreserved.trans hprocm hprocc) hprocf,
          hbrkf.trans (hbrkc.trans hbrkm), hpermFinal, hphysFinal, ?_, ?_⟩
        · have hs := tierCAllocatorMetaRestored_preserved (saved := s0) hcsf
          rcases hs with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
          exact CalleeSavedPreserved.trans
            ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
              g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩ hcsRestore
        · unfold physPlusRw
          rw [hphysFinal, rwBytes_congr (congrFun hpermFinal)]
        · apply Entails.trans heframe
          apply Entails.trans (sepConj_mono_left her)
          rw [hbrkf]
          sep_entail
      · exact False.elim (not_satisfies_false_sepConj hoom.2)
  · exact ⟨sc, hsteps, Or.inr (Or.inr hoom)⟩

end CaseStudies.AlloyRlp.Proofs
