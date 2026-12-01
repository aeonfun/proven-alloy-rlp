module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyCommit
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyDecommit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete actual lazy-success continuation: MAP_FIXED guard decommit,
real context stores, activation/link/header/slot writes, full ABI restoration
and RET. Actual new-page ownership is consumed to rebuild the full concrete
successor core; fresh mapping reservations are retained separately. The real
guard decommit refunds exactly4096 physical bytes. No allocator premise. -/
theorem tierCAllocatorVm_meta_lazy_complete [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (secret : BitVec 64) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 0#32)
    (hfit : brkStart.toNat + 8192 ≤ 2^48) (hbrk : s0.brk = brkStart + 8192#64)
    (hpc : s0.pc = tierCMetaMapPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx22 : s0.readReg64 .x22 = brkStart + 8192#64) (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (tierCAllocatorMetaPendingCore γ A st
        { st.ctx with secret := secret, initDone := 1#32, brk := brkStart } ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (brkStart ↦ₛ List.replicate 8192 0#8) ∗ memMapped brkStart 8192 ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => sf.readReg64 .x0 = brkStart + 4096#64 + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧ sf.physMemAvail = s0.physMemAvail + 4096 ∧
        sf.mem.perm = (((s0.mem.unmapNonFrozen brkStart 4096).mapZero brkStart 4096).setPermNonFrozen
          brkStart 4096 Perm.protNone).perm ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          ((brkStart + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterLazy st brkStart secret) ∗
          stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memMapped brkStart 8192)) := by
  dsimp only
  have hdecommit := tierCAllocatorVm_meta_lazy_decommit s0 γ st brkStart secret errno
    hw.brk_bounds.1 (Nat.dvd_of_mod_eq_zero hw.brk_bounds.2.1) hfit
    hpc hrun hsp hcl hx1 hx24
  have hf := heapVecU8_frame hdecommit (F := tierCAllocatorMetaSaved s0.sp saved)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaMapPl25.base + 508#64) hcl
  refine SepWP.weaken_pre (by sep_entail) (SepWP.seq hf ?_)
  intro sm Q hpcm hrunm ⟨Qr, ⟨hspm, hcsm, her⟩, heframe⟩
  apply SepWP.weaken_pre (Entails.trans heframe (sepConj_mono_left her))
  simp only [tierCAllocatorVmMmapDecommitSpec, sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hprocm, hbrkm, _, _, hpermm, hphysm, hconservem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have h20m : sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
    hcsm.readReg64_x20.trans hx20
  have h22m : sm.readReg64 .x22 = brkStart + 8192#64 := hcsm.readReg64_x22.trans hx22
  have h21m : sm.readReg64 .x21 = brkStart + 4096#64 := by
    have hh := hcsm.readReg64_x21
    simpa only [arm64_norm, hx22, hx24, show brkStart + 8192#64 - 4096#64 = brkStart + 4096#64 by bv_arith] using hh
  have hcommit := SepWP.of_sameHooks
    (P := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
    (Q := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaMapPC25, tierCMetaNextPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_lazy_commit sm γ st brkStart secret hpcm hrunm hclm h20m h22m (hcsm.readReg64_x24.trans hx24))
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaMapPl25.base + 672#64) hclm
  refine SepWP.bind_sepPost hcommit
    (F := stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
      (brkStart ↦ₙ List.replicate 4096 0#8) ∗ memMapped brkStart 4096 ∗
      ((brkStart + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗ memMapped (brkStart + 4096#64) 4096 ∗
      tierCAllocatorMetaSaved s0.sp saved)
    (by sep_entail) ?_
  intro sc hpcc hrunc hp
  rcases hp with ⟨_, _, hspc, hcsc, hprocc, hpermc, hphysc, hbrkc⟩
  apply SepWP.done hpcc hrunc
  intro hclc
  have hrebuild := SepWP.of_sameHooks
    (P := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
    (Q := tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaMapPC25, tierCMetaActPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclc 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_lazy_rebuild sc saved inflight γ brkStart brk liveCost peakCost st secret
      hw hinflight hinit (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hfit)
      (hbrkc.trans (hbrkm.trans hbrk)) hpcc hrunc
      (by simpa only [State.spAligned, hspc, hspm] using hsp) hclc
      (hcsc.readReg64_x20.trans h20m) (hcsc.readReg64_x21.trans h21m))
  have hrebuildF := heapVecU8_frame hrebuild (F := stackFrame s0 64 ∗
    ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ memMapped brkStart 4096 ∗ memMapped (brkStart + 4096#64) 4096)
  refine SepWP.weaken_pre (by simp only [hspc, hspm]; sep_entail)
    (SepWP.mono hrebuildF ?_ (by wp_close_oom_default))
  intro sf Qf _ _ ⟨Qs, ⟨hp, hepost⟩, heframef⟩
  rcases hp with ⟨h0f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩
  have hcsDec : CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved)
      (tierCAllocatorMetaRestored sm saved) := by
    simpa only [tierCAllocatorMetaRestored, arm64_norm] using
      (tierCAllocatorMetaRestored_preserved (saved := saved) hcsm)
  have hcsCommit := tierCAllocatorMetaRestored_preserved (saved := saved) hcsc
  refine ⟨h0f, hspf.trans (congrArg (· + 80#64) (hspc.trans hspm)),
    CalleeSavedPreserved.trans (CalleeSavedPreserved.trans hcsDec hcsCommit) hcsf,
    MallocngProcPreserved.trans (MallocngProcPreserved.trans hprocm hprocc) hprocf,
    hbrkf.trans (hbrkc.trans hbrkm), ?_, hphysf.trans (hphysc.trans hphysm),
    hpermf.trans (hpermc.trans hpermm), ?_⟩
  · unfold physPlusRw
    rw [hphysf, hphysc, rwBytes_congr (congrFun hpermf), rwBytes_congr (congrFun hpermc)]
    exact hconservem
  · apply Entails.trans heframef
    apply Entails.trans (sepConj_mono_left hepost)
    simp only [hspc, hspm, hbrkc, hbrkm]
    rw [memMapped_split brkStart 4096 4096 (by decide)]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
