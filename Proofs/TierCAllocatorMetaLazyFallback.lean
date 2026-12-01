module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyReject
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual rejected lazy growth through brk-disable, real metadata reserve,
promotion, activation and full RET. Original zero-state WF establishes the
failed initialized core. Both local reserves are internal obligations for the
enclosing reviewed-resource proof; no syscall-success/disjointness or allocator
premise is used, and every unrelated core/caller resource is retained. -/
theorem tierCAllocatorVm_meta_lazy_fallback [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (secret queriedBrk : BitVec 64) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaNextPl25.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hgap : MallocngHasGap s0.mem 8192) (hpage : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let failed := tierCAllocatorMetaAfterLazyReject st secret
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (tierCAllocatorMetaPendingCore γ A st
        { st.ctx with secret := secret, initDone := 1#32, brk := queriedBrk } ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => ∃ mb : BitVec 64,
        mb.toNat + 8192 ≤ 2^48 ∧ sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = (((s0.mem.mapZero mb 8192).setPermNonFrozen mb 8192 Perm.protNone).setPermNonFrozen
          (mb + 4096#64) 4096 Perm.rw).perm ∧ s0.mem.canMap mb 8192 = true ∧
        s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost
            (tierCAllocatorMetaAfterReserve failed mb) ∗
          stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  dsimp only
  let failed := tierCAllocatorMetaAfterLazyReject st secret
  obtain ⟨hwf, _, _, hfree, hbump, _, _, _, _⟩ :=
    tierCAllocatorMetaAfterLazyReject_transition secret hw hi hinit
  have hz := (hw.initZero_wf hinit).1
  have hcount : failed.ctx.availMetaAreaCount = 0#64 := by
    change st.ctx.availMetaAreaCount = 0#64
    rw [hz]; rfl
  have hshift : failed.ctx.metaAllocShift = 0#64 := by
    change st.ctx.metaAllocShift = 0#64
    rw [hz]; rfl
  have hlen : 4096 * 2 ^ (failed.ctx.metaAllocShift.toNat + 1) = 8192 := by rw [hshift]; rfl
  have hreject := tierCAllocatorVm_meta_lazy_reject s0 inflight γ brkStart b ivs st secret
    queriedBrk hw hi hinit hpc hrun hcl hx20
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaNextPl25.base + 324#64) hcl
  refine SepWP.bind_sepPost hreject
    (F := stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ tierCAllocatorMetaSaved s0.sp saved)
    (by sep_entail) ?_
  intro sm hpcm hrunm hp
  rcases hp with ⟨_, _, _, hspm, hcsm, hprocm, hpermm, hphysm, hbrkm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk
      b.liveCost b.peakCost failed := by rwa [hbrkm]
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
    (Q := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaNextPC25, tierCMetaMapPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_reserve_complete sm saved inflight γ brkStart b.liveCost b.peakCost
      failed errno hwM hinflight rfl hfree hbump hcount rfl hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) hclm
      (hcsm.readReg64_x20.trans hx20) (hcsm.readReg64_x24.trans hx24)
      (by rw [hlen]; exact tierCAllocatorVm_gap_of_perm hpermm hgap)
      (by rwa [hphysm]))
  simp only [hlen] at hcall
  refine SepWP.weaken_pre ?_ (SepWP.mono hcall ?_ (by wp_close_oom_default))
  · simp only [hspm, hbrkm, hprocm.2.2.1]
    sep_entail
  · intro sf Qf _ _ hp
    rcases hp with ⟨mb, hfit, h0f, hspf, hcsf, hprocf, hbrkf, hconservef, hpermf,
      hcanf, hphysf, her⟩
    have hc : physPlusRw sm = physPlusRw s0 := by
      unfold physPlusRw
      rw [hphysm, rwBytes_congr (congrFun hpermm)]
    have hperm : sf.mem.perm = (((s0.mem.mapZero mb 8192).setPermNonFrozen mb 8192
        Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm := by
      rw [hpermf]
      funext a
      simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, hpermm]
    refine ⟨mb, hfit, h0f, hspf.trans (congrArg (· + 80#64) hspm),
      CalleeSavedPreserved.trans (tierCAllocatorMetaRestored_preserved hcsm) hcsf,
      MallocngProcPreserved.trans hprocm hprocf, hbrkf.trans hbrkm,
      hconservef.trans hc, hperm, ?_, ?_, ?_⟩
    · simpa only [Memory.canMap_congr hpermm] using hcanf
    · rwa [hphysm] at hphysf
    · simpa only [stackFrame, hspm, hbrkm, hprocm.2.2.1] using her

end CaseStudies.AlloyRlp.Proofs
