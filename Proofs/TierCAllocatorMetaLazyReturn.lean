module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyResources
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaInitializedPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original zero-init metadata entry through its actual growing SVC, real
result dispatch, and both complete continuations. The local two-page/gap
obligations exclude only actual VM exhaustion. All144scratch bytes, errno,
full concrete successor and current interval cover are returned. No allocator
contract or independent syscall-success premise is used. -/
theorem tierCAllocatorVm_meta_lazy_return [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart) (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : MallocngHasGap s0.mem 8192) (hpages : 8192 ≤ s0.physMemAvail)
    (R : SepProp)
    (hm : s0.mem ⊨ (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗ R) :
    ∃ sf, Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sf ∧
      sf.pc = s0.readReg64 .lr ∧ sf.status = .Running ∧
      ∃ (ivsf : List (BitVec 64 × Nat)) (Q : SepProp), sf.mem ⊨ Q ∗ R ∧
        tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q ∧
        s0.physMemAvail - 4096 ≤ sf.physMemAvail := by
  let P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hpref := tierCAllocatorVm_meta_lazy_grow_from_entry_total s0 inflight γ brkStart
    b.liveCost b.peakCost st hw hbrkStart hinit hpc hrun hsp hcl hpages
  have hprefF := heapVecU8_frame hpref (F := ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
  obtain ⟨sc, hs, hnormal | hoom⟩ := (SepWP.to_reaches_pc (R := R) hprefF (Satisfies.of_entails hm (by sep_entail)))
    ((hcl 25 (by decide)).of_base_code rfl rfl)
  · rcases hnormal with ⟨hpcc, hrunc, Qc, hmc, Qp, hp, heframe⟩
    rcases hp with ⟨sq, secret, Qr, hsq, hq, hg, he⟩
    rcases hq with ⟨hpcq, hrunq, h1q, h19q, h20q, h21q, h24q, hspq, hspaq,
      hcsq, hprocq, hpermq, hphysq, hbrkq⟩
    rcases hg with ⟨ss, hss, hpcs, hruns, hbrks, hperms, hphyss, hprocs,
      hspc, h1c, h22c, hcsc, her⟩
    have hmc' := Satisfies.of_entails hmc
      (Entails.trans (sepConj_mono_left heframe)
        (Entails.trans (sepConj_mono_left (sepConj_mono_left he))
          (by apply sepConj_mono_left; apply sepConj_mono_left; exact sepConj_mono_left her)))
    simp only [tierCAllocatorVmMetaMappedGrowthPost, sepExists_sepConj_left,
      satisfies_sepExists] at hmc'
    obtain ⟨ok, hmc'⟩ := hmc'
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hmc'
    obtain ⟨⟨hprocc, h0c, hbrkc, hpermc, hphysc, hdelta, hconservec, hupc, hguard⟩, hmc'⟩ := hmc'
    have hbrk0 : s0.brk = brkStart := (hw.initZero_wf hinit).2.2.2.2.2.2.2.2.2.2.2
    have hbrks0 : ss.brk = brkStart := hbrks.trans (hbrkq.trans hbrk0)
    have hnewNat : (sq.brk + 8192#64).toNat = brkStart.toNat + 8192 := by
      rw [hbrkq, hbrk0, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := hw.brk_bounds.2.2.2.2; rw [hbrk0] at this; omega)]
    have hlen : (sq.brk + 8192#64).toNat - ss.brk.toNat = 8192 := by rw [hnewNat, hbrks0]; omega
    have hclc := hcl.of_keepsFrozen hs.keepsFrozen
    have hdispatch := SepWP.of_sameHooks (P := P)
      (Q := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaNextPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclc 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_lazy_grow_dispatch sc hpcc hrunc)
    obtain ⟨sd, hsd, hret | hoom⟩ := (SepWP.to_reaches_pc hdispatch
      (by simpa only [emp_sepConj] using hmc')) ((hclc 25 (by decide)).of_base_code rfl rfl)
    · rcases hret with ⟨hpcd, hrund, Qd, hmd, ⟨hmemd, hphysd, hbrkd, hspd, hcsd, hprocd, h1d⟩, hed⟩
      have hmd' := Satisfies.of_entails hmd (sepConj_mono_left hed)
      simp only [emp_sepConj] at hmd'
      have hcld := hclc.of_keepsFrozen hsd.keepsFrozen
      have hspd0 : sd.sp = s0.sp - 80#64 := hspd.trans (hspc.trans hspq)
      have hspad : sd.spAligned = true := by
        simpa only [State.spAligned, hspd, hspc] using hspaq
      have h20d := hcsd.readReg64_x20.trans (hcsc.readReg64_x20.trans h20q)
      have h24d := hcsd.readReg64_x24.trans (hcsc.readReg64_x24.trans h24q)
      have h22d := hcsd.readReg64_x22.trans h22c
      have hcsRestore : CalleeSavedPreserved s0 (tierCAllocatorMetaRestored sd s0) := by
        have hh := CalleeSavedPreserved.trans
          (tierCAllocatorMetaRestored_preserved (saved := s0) hcsc)
          (tierCAllocatorMetaRestored_preserved (saved := s0) hcsd)
        rcases hcsq with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
        exact CalleeSavedPreserved.trans
          ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
            g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩ hh
      have hproc0 := MallocngProcPreserved.trans
        (MallocngProcPreserved.trans (MallocngProcPreserved.trans hprocq hprocs) hprocc) hprocd
      have hpermss : ss.mem.perm = s0.mem.perm := hperms.trans hpermq
      have hphysss : ss.physMemAvail = s0.physMemAvail := hphyss.trans hphysq
      have hconservess : physPlusRw ss = physPlusRw s0 := by
        unfold physPlusRw; rw [hphysss, rwBytes_congr (congrFun hpermss)]
      have hconserved : physPlusRw sd = physPlusRw sc := by
        unfold physPlusRw; rw [hphysd, hmemd]
      cases ok with
      | true =>
        simp only [↓reduceIte, hlen] at h0c hbrkc hpermc hphysc hguard hmd'
        obtain ⟨hfit, hcan, hphysEnough⟩ := hguard
        have heq : sc.readReg64 .x22 = sc.readReg64 .x0 := h22c.trans h0c.symm
        simp only [heq, ↓reduceIte] at hpcd
        have hfit0 : brkStart.toNat + 8192 ≤ 2^48 := by rwa [hnewNat] at hfit
        have hbrkd0 : sd.brk = brkStart + 8192#64 := by rw [hbrkd, hbrkc, hbrkq, hbrk0]
        have hcall := SepWP.of_sameHooks (P := P)
          (Q := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
          (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaMapPC25,
            PlacedLib.externAt?_program_rebase_none]) rfl
          ((hcld 25 (by decide)).of_base_code rfl rfl)
          (tierCAllocatorVm_meta_lazy_complete sd s0 inflight γ brkStart s0.brk
            b.liveCost b.peakCost st secret errno hw hinflight hinit hfit0 hbrkd0
            hpcd hrund hspad hcld (h1d.trans h1c) h20d
            (by simpa only [hbrkq, hbrk0] using h22d) h24d)
        have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
        obtain ⟨sf, htail, hnormal | hoom⟩ := (SepWP.to_reaches_pc (R := R) hf (Satisfies.of_entails hmd' (by
            simp only [hbrkq, hbrk0, hbrks0, hspd0, stackFrame,
              stackFrameAt_eq_memRegion _ 64 (by decide), hproc0.2.2.1]
            sep_entail)))
          ((hcld 25 (by decide)).of_base_code rfl rfl)
        · rcases hnormal with ⟨hpcf, hrunf, Qf, hmf, Qs,
            ⟨h0f, hspf, hcsf, hprocf, hbrkf, hcf, hphysf, hpermf, herf⟩, hef⟩
          let after := tierCAllocatorMetaAfterLazy st brkStart secret
          let Qout := stackFrame s0 144 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
            MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk b.liveCost b.peakCost after ∗
            ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
          have hmfOut : sf.mem ⊨ Qout ∗ R := by
            have hmAll := Satisfies.of_entails hmf
              (Entails.trans (sepConj_mono_left hef) (sepConj_mono_left (sepConj_mono_left herf)))
            apply Satisfies.drop_left (P := memMapped brkStart 8192)
            apply Satisfies.of_entails hmAll
            apply Entails.trans (Q := memMapped brkStart 8192 ∗
              (((tierCAllocatorMetaSaved sd.sp s0 ∗ stackFrame sd 64 ∗ memRegion (s0.sp - 16#64) 16) ∗
                ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
                MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk b.liveCost b.peakCost after ∗
                ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗ R))
            · dsimp only [after, A]
              simp only [h0f, hbrkf, hproc0.2.2.1, hspd0]
              sep_entail
            · dsimp only [Qout]
              exact sepConj_mono_right (sepConj_mono_left
                (sepConj_mono_left (tierCAllocatorMetaSaved_reserve_scratch s0 sd s0 hspd0)))
          have hgrow : sd.mem.perm = (s0.mem.mapZero brkStart 8192).perm := by
            rw [hmemd, hpermc, hbrks0]
            funext a; simp only [Memory.perm_mapZero, hpermss]
          have hcan0 : s0.mem.canMap brkStart 8192 = true := by
            simpa only [hbrks0, Memory.canMap_congr hpermss] using hcan
          have hcountAfter := (tierCAllocatorMetaAfterLazy_counts hw hi hinit secret).1
          refine ⟨sf, hs.trans (hsd.trans htail), hpcf, hrunf,
            dynamicRootRegions after, Qout, hmfOut, ?_, ?_⟩
          · refine ⟨after, (by constructor <;> rfl), rfl, hcountAfter.2.2.2.2.1, rfl, rfl, ?_, ?_,
              CalleeSavedPreserved.trans hcsRestore hcsf,
              MallocngProcPreserved.trans hproc0 hprocf,
              hcf.trans (hconserved.trans (hconservec.trans hconservess)),
              tierCAllocatorMetaLazy_upgrade s0.mem sd.mem sf.mem brkStart ivs hcan0 hgrow hpermf,
              ?_, Entails.refl _⟩
            · rw [h0f]; rfl
            · rw [hspf, hspd0]; bv_arith
            · rw [hi.2.2.1]
              exact tierCAllocatorMetaLazy_no_orphans hw hinit secret s0.mem sd.mem sf.mem hfit0 hgrow hpermf
          · rw [hphysf, hphysd, hphysc, hphysss]; omega
        · exact False.elim (not_satisfies_false_sepConj hoom.2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0c hbrkc hpermc hphysc hmd'
        have hne : sc.readReg64 .x22 ≠ sc.readReg64 .x0 := by
          rw [h22c, h0c, hbrks, hbrkq]; bv_arith
        simp only [hne, ↓reduceIte] at hpcd
        have hbrkd0 : sd.brk = s0.brk := hbrkd.trans (hbrkc.trans (hbrks.trans hbrkq))
        have hpermd0 : sd.mem.perm = s0.mem.perm := by rw [hmemd]; exact hpermc.trans hpermss
        have hphysd0 : sd.physMemAvail = s0.physMemAvail := hphysd.trans (hphysc.trans hphysss)
        have hwD : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sd.brk b.liveCost b.peakCost st := by rwa [hbrkd0]
        have hcall := SepWP.of_sameHooks (P := P)
          (Q := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
          (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaNextPC25,
            PlacedLib.externAt?_program_rebase_none]) rfl
          ((hcld 25 (by decide)).of_base_code rfl rfl)
          (tierCAllocatorVm_meta_lazy_fallback sd s0 inflight γ brkStart b ivs st secret sq.brk errno
            hwD hi hinflight hinit hpcd hrund hspad hcld h20d h24d
            (tierCAllocatorVm_gap_of_perm hpermd0 hgap) (by rw [hphysd0]; omega))
        have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 16#64) 16)
        obtain ⟨sf, htail, hnormal | hoom⟩ := (SepWP.to_reaches_pc (R := R) hf (Satisfies.of_entails hmd' (by
            simp only [hspd0, stackFrame, stackFrameAt_eq_memRegion _ 64 (by decide), hproc0.2.2.1]
            sep_entail)))
          ((hcld 25 (by decide)).of_base_code rfl rfl)
        · rcases hnormal with ⟨hpcf, hrunf, Qf, hmf, Qs,
            ⟨mb, hfit, h0f, hspf, hcsf, hprocf, hbrkf, hcf, hpermf, hcan, hphysf, herf⟩, hef⟩
          let failed := tierCAllocatorMetaAfterLazyReject st secret
          let after := tierCAllocatorMetaAfterReserve failed mb
          obtain ⟨hwFailed, hiFailed, hroots, hfree, hbump, _, _, _, _⟩ :=
            tierCAllocatorMetaAfterLazyReject_transition secret hw hi hinit
          have hpermFinal : sf.mem.perm = (((s0.mem.mapZero mb 8192).setPermNonFrozen mb 8192
              Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm := by
            rw [hpermf]; funext a
            simp only [Memory.perm_mapZero, Memory.perm_setPermNonFrozen, hpermd0]
          have hcan0 : s0.mem.canMap mb 8192 = true := by simpa only [Memory.canMap_congr hpermd0] using hcan
          have hcount0 : failed.ctx.availMetaAreaCount = 0#64 := by
            change st.ctx.availMetaAreaCount = 0#64
            rw [(hw.initZero_wf hinit).1]; rfl
          have hshift0 : failed.ctx.metaAllocShift = 0#64 := by
            change st.ctx.metaAllocShift = 0#64
            rw [(hw.initZero_wf hinit).1]; rfl
          have hlen0 : 4096 * 2 ^ (failed.ctx.metaAllocShift.toNat + 1) = 8192 := by rw [hshift0]; rfl
          refine ⟨sf, hs.trans (hsd.trans htail), hpcf, hrunf, dynamicRootRegions after, Qf, hmf, ?_, ?_⟩
          · refine ⟨after, (by constructor <;> rfl), rfl, tierCAllocatorMetaAppend_count hwFailed hiFailed hinflight hfree hbump _,
              rfl, rfl, ?_, ?_, CalleeSavedPreserved.trans hcsRestore hcsf,
              MallocngProcPreserved.trans hproc0 hprocf,
              hcf.trans (hconserved.trans (hconservec.trans hconservess)),
              tierCAllocatorMetaReserve_upgrade s0.mem sf.mem mb 8192 ivs (by decide) hcan0 hpermFinal,
              ?_, ?_⟩
            · rw [h0f]; rfl
            · rw [hspf, hspd0]; bv_arith
            · rw [hi.2.2.1, ← hroots]
              apply tierCAllocatorMetaAfterReserve_no_orphans hwFailed hinflight hfree hbump hcount0 mb
              · change mb.toNat + (4096 * 2 ^ (failed.ctx.metaAllocShift.toNat + 1)) ≤ 2^48
                rw [hlen0]; exact hfit
              · change sf.mem.perm = (((s0.mem.mapZero mb (4096 * 2 ^ (failed.ctx.metaAllocShift.toNat + 1))).setPermNonFrozen mb (4096 * 2 ^ (failed.ctx.metaAllocShift.toNat + 1)) Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm
                rw [hlen0]; exact hpermFinal
            · apply Entails.trans hef
              apply Entails.trans (sepConj_mono_left herf)
              apply Entails.trans (Q := (tierCAllocatorMetaSaved sd.sp s0 ∗ stackFrame sd 64 ∗
                memRegion (s0.sp - 16#64) 16) ∗
                ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
                MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk b.liveCost b.peakCost after ∗
                ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
              · dsimp only [A, after, failed]
                simp only [h0f, hbrkf, hproc0.2.2.1, hspd0]
                sep_entail
              · exact sepConj_mono_left (tierCAllocatorMetaSaved_reserve_scratch s0 sd s0 hspd0)
          · rwa [hphysd0] at hphysf
        · exact False.elim (not_satisfies_false_sepConj hoom.2)
    · exact False.elim (not_satisfies_false_sepConj hoom.2)
  · exact False.elim (not_satisfies_false_sepConj hoom.2)

end CaseStudies.AlloyRlp.Proofs
