module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Full reserve return relative to the original metadata entry. The failed
brk context is retained in the successor, with every original caller resource. -/
def tierCAllocatorMetaFallbackPost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (st : MallocngSt) (errno : BitVec 32)
    (sf : State) (Q : SepProp) : Prop :=
  let failed := tierCAllocatorMetaAfterBrkReject st
  let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  ∃ mb : BitVec 64,
    mb.toNat + len ≤ 2^48 ∧ sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧
    sf.mem.perm = (((s0.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm ∧ s0.mem.canMap mb len = true ∧
    s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (tierCAllocatorMetaAfterReserve failed mb)) s0.mem sf.mem ∧
    (Q ⊢ stackFrame s0 144 ∗ (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost
        (tierCAllocatorMetaAfterReserve failed mb) ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))

/-- The actual rejected first-brk state continues through reserve, promotion,
activation and RET. The saved original frame and errno cell are reassembled
into the original 144 bytes. All equalities are relative to the original
entry, including the exact permission update and no-orphan mapping cover. -/
theorem tierCAllocatorVm_meta_reserve_after_reject [RlpTierCHeapPlaced]
    (s0 sm : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (hpc : sm.pc = tierCMetaExhaustedPl25.base + 324#64) (hrun : sm.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sm.mem)
    (hgap : MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpage : 4096 ≤ s0.physMemAvail)
    (Q : SepProp)
    (hp : tierCAllocatorMetaBrkReservePost s0 inflight γ brkStart b st sm Q) :
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (s0.readReg64 .lr) sm
      (Q ∗ memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (tierCAllocatorMetaFallbackPost s0 inflight γ brkStart b st errno) := by
  rcases hp with ⟨hspm, h20m, h24m, hcsm, hprocm, hbrkm, hpermm, hphysm, hconservem, he⟩
  let failed := tierCAllocatorMetaAfterBrkReject st
  have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk
      b.liveCost b.peakCost failed := by
    rw [hbrkm]
    exact (tierCAllocatorMetaAfterBrkReject_transition hw hi hinit).1
  have hspam : sm.spAligned = true := by
    simp only [State.spAligned, hspm]
    exact spAligned_sub s0.sp 80#64 hsp
  have hgapM := tierCAllocatorVm_gap_of_perm hpermm hgap
  have hpageM : 4096 ≤ sm.physMemAvail := by rwa [hphysm]
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
    (Q := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaExhaustedPC25, tierCMetaMapPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hcl 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_reserve_complete sm s0 inflight γ brkStart b.liveCost b.peakCost
      failed errno hwM hinflight hinit hfree hbump hcount rfl hpc hrun hspam hcl h20m h24m
      hgapM hpageM)
  have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 16#64) 16)
  have hwrap : stackFrame sm 64 =
      memRegion (s0.sp - 144#64) 16 ∗ stackFrameAt (s0.sp - 80#64) 48 := by
    simp only [stackFrame, hspm]
    rw [show s0.sp - 80#64 - 64#64 = s0.sp - 144#64 by bv_arith]
    rw [memRegion_split (s0.sp - 144#64) 16 48 (by decide),
      stackFrameAt_eq_memRegion (s0.sp - 80#64) 48 (by decide)]
    rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
    congr 1
    congr 1
    bv_arith
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
  · apply Entails.trans (sepConj_mono_left he)
    rw [hwrap]
    simp only [hspm, hbrkm, hprocm.2.2.1]
    sep_entail
  · intro sf Qf _ _ ⟨Qr, ⟨mb, hfitf, h0f, hspf, hcsf, hprocf, hbrkf, hconservef, hpermf, hcanf, hphysf, her⟩,
      heframe⟩
    have hcsPrefix : CalleeSavedPreserved s0 (tierCAllocatorMetaRestored sm s0) := by
      rcases hcsm with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
      exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
        g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩
    have hpermFinal : sf.mem.perm =
        (((s0.mem.mapZero mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))).setPermNonFrozen
          mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm := by
      rw [hpermf]
      funext a
      simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, hpermm,
        failed, tierCAllocatorMetaAfterBrkReject]
    refine ⟨mb, hfitf, h0f, by rw [hspf, hspm]; bv_arith,
      CalleeSavedPreserved.trans hcsPrefix hcsf, MallocngProcPreserved.trans hprocm hprocf,
      hbrkf.trans hbrkm, hconservef.trans hconservem, hpermFinal,
      by simpa only [Memory.canMap_congr hpermm, failed, tierCAllocatorMetaAfterBrkReject] using hcanf,
      (by rwa [hphysm] at hphysf), ?_, ?_⟩
    · exact tierCAllocatorMetaAfterReserve_no_orphans
        (tierCAllocatorMetaAfterBrkReject_transition hw hi hinit).1
        hinflight hfree hbump hcount mb hfitf s0.mem sf.mem hpermFinal
    · apply Entails.trans heframe
      apply Entails.trans (sepConj_mono_left her)
      apply Entails.trans (Q :=
        (tierCAllocatorMetaSaved sm.sp s0 ∗ stackFrame sm 64 ∗ memRegion (s0.sp - 16#64) 16) ∗
        (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
        MallocngCoreStInflightA (inflight + 1) γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart s0.brk b.liveCost b.peakCost (tierCAllocatorMetaAfterReserve failed mb) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      · simp only [hspm, hbrkm, hprocm.2.2.1]
        sep_entail
      · exact sepConj_mono_left (tierCAllocatorMetaSaved_reserve_scratch s0 sm s0 hspm)

end CaseStudies.AlloyRlp.Proofs
