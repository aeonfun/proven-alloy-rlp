module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Complete actual metadata reserve, context commit, page promotion,
activation and RET over the current concrete core. Local VA/physical reserves
exclude exactly the real VM OOM alternatives. These are internal composition
obligations, with no independent allocation-success or disjointness premise. -/
theorem tierCAllocatorVm_meta_reserve_complete [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (hneg : st.ctx.brk = -1#64)
    (hpc : s0.pc = tierCMetaMapPl25.base + 324#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hgap : MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpage : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => ∃ mb : BitVec 64,
        mb.toNat + len ≤ 2^48 ∧ sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = (((s0.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm ∧ s0.mem.canMap mb len = true ∧
        s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterReserve st mb) ∗
          stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
  obtain ⟨_, _, hlo, hhi, hdvd, _⟩ :=
    tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount
  have hreserve := tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_core_reserve s0 inflight γ brkStart liveCost peakCost st errno
      hw hinflight hfree hbump hcount hpc hrun hsp hcl hx20 hx24)
    (fun sf R hm => tierCAllocatorVm_mmapReserve_oom_false _ _ _ s0 sf R
      (by simpa only [pageAlignUp_of_dvd hdvd] using hgap) hm)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaMapPl25.base + 368#64) hcl
  refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hreserve
    (F := ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ tierCAllocatorMetaSaved s0.sp saved) ?_)
  intro sc Q hpcc hrunc ⟨hspc, hcsc, mb, h0c, hne0, hneneg, hal, hfit, hdisj,
    hprocc, hbrkc, hpermc, hphysc, hconservec, hcanc, her⟩
  apply SepWP.weaken_pre (sepConj_mono_left her)
  apply SepWP.done hpcc hrunc
  intro hclc
  have hwC : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sc.brk liveCost peakCost st := by
    rwa [hbrkc]
  have h24c : sc.readReg64 .x24 = 4096#64 := hcsc.readReg64_x24.trans hx24
  have h20c : sc.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
    hcsc.readReg64_x20.trans hx20
  have hspa : sc.spAligned = true := by simpa only [State.spAligned, hspc] using hsp
  have hcommit := SepWP.of_sameHooks
    (P := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
    (Q := tierCMetaReservePC25.rebase tierCMetaReservePl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaMapPC25, tierCMetaReservePC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclc 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_reserve_commit_core sc inflight γ brkStart liveCost peakCost st mb
      hwC hneneg hal (by omega) hpcc hrunc hclc h0c
      (by simpa only [arm64_norm] using hcsc.readReg64_x22)
      (by simpa only [arm64_norm] using hcsc.readReg64_x23) h24c)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaMapPl25.base + 548#64) hclc
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcommit
    (F := (mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗ stackFrame s0 64 ∗
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ tierCAllocatorMetaSaved s0.sp saved) ?_)
  · rw [hbrkc]; sep_entail
  · intro sm Qm hpcm hrunm ⟨⟨h0m, h21m, h22m, h23m, h24m, hspm, hprocm,
      hcsm, hpermm, hphysm, hbrkm⟩, hem⟩
    apply SepWP.weaken_pre (sepConj_mono_left hem)
    apply SepWP.done hpcm hrunm
    intro hclm
    have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk liveCost peakCost st := by
      rwa [hbrkm, hbrkc]
    have h20m : sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
      hcsm.readReg64_x20.trans h20c
    have hspam : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hspa
    have hphysM : 4096 ≤ sm.physMemAvail := by rw [hphysm, hphysc]; exact hpage
    have hfinish := SepWP.of_sameHooks
      (P := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (Q := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaMapPC25, tierCMetaReusePC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_mprotect_total nestedMpl (mb + 4096#64)
        (List.replicate 4096 0#8) 4096 sm hphysM
        (tierCAllocatorVm_meta_reserve_finish sm saved inflight γ brkStart mb liveCost peakCost st
          hwM hinflight hinit hfree hbump hcount hneg hne0 hal hfit hdisj
          hpcm hrunm hspam hclm h20m h21m h24m))
    have hf := heapVecU8_frame hfinish
      (F := memRegion (s0.sp - 64#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
    have hstack : stackFrame s0 64 = stackFrame sm 48 ∗ memRegion (s0.sp - 64#64) 16 := by
      simp only [stackFrame, hspm, hspc]
      rw [memRegion_split (s0.sp - 64#64) 16 48 (by decide)]
      rw [show s0.sp - 64#64 + 16#64 = s0.sp - 48#64 by bv_arith]
      exact sepConj_comm _ _
    refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
    · rw [hstack, hspm, hspc]
      sep_entail
    · intro sf Qf _ _ ⟨Qr, ⟨h0f, hspf, hcsf, hprocf, hbrkf, hconservef, hpermf, _, hphysf, hef⟩, heframe⟩
      have hcsR : CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved)
          (tierCAllocatorMetaRestored sm saved) := by
        have hc1 := tierCAllocatorMetaRestored_preserved (saved := saved) hcsc
        have hc2 := tierCAllocatorMetaRestored_preserved (saved := saved) hcsm
        simp only [tierCAllocatorMetaRestored, arm64_norm] at hc1 hc2 ⊢
        exact CalleeSavedPreserved.trans hc1 hc2
      have hconservem : physPlusRw sm = physPlusRw sc := by
        unfold physPlusRw
        rw [hphysm, rwBytes_congr (congrFun hpermm)]
      have hpermFinal : sf.mem.perm =
          (((s0.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm := by
        rw [hpermf]
        funext a
        simp only [Memory.perm_setPermNonFrozen, hpermm, hpermc, len]
      refine ⟨mb, hfit, h0f, hspf.trans (by rw [hspm, hspc]),
        CalleeSavedPreserved.trans hcsR hcsf,
        MallocngProcPreserved.trans (MallocngProcPreserved.trans hprocc hprocm) hprocf,
        hbrkf.trans (hbrkm.trans hbrkc),
        hconservef.trans (hconservem.trans hconservec), hpermFinal, hcanc,
        (by simpa only [hphysm, hphysc] using hphysf), ?_⟩
      apply Entails.trans heframe
      apply Entails.trans (sepConj_mono_left hef)
      rw [hstack]
      simp only [hspm, hspc, hbrkm, hbrkc]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
