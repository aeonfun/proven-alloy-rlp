module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveFootprint

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Forget only the values of the eight saved metadata words. -/
theorem tierCAllocatorMetaSaved_region (sp : BitVec 64) (saved : State) :
    tierCAllocatorMetaSaved sp saved ⊢ memRegion sp 64 := by
  simp only [tierCAllocatorMetaSaved, show (64 : Nat) = 8 * 8 by rfl,
    memRegion_cells _ 8 (by decide)]
  simp only [cells_succ, cells_zero, sepConj_emp, sepExists_sepConj_right, sepExists_sepConj_left]
  apply Entails.sepExists_right (saved.readReg64 .fp)
  apply Entails.sepExists_right (saved.readReg64 .lr)
  apply Entails.sepExists_right (saved.readReg64 .x19)
  apply Entails.sepExists_right (saved.readReg64 .x20)
  apply Entails.sepExists_right (saved.readReg64 .x21)
  apply Entails.sepExists_right (saved.readReg64 .x22)
  apply Entails.sepExists_right (saved.readReg64 .x23)
  apply Entails.sepExists_right (saved.readReg64 .x24)
  sep_entail

/-- Recover the entire original metadata/reserve scratch region from the
eight saved words, the wrapper's 64 bytes and the untouched top 16 bytes. -/
theorem tierCAllocatorMetaSaved_reserve_scratch (s0 sm saved : State)
    (hsp : sm.sp = s0.sp - 80#64) :
    tierCAllocatorMetaSaved sm.sp saved ∗ stackFrame sm 64 ∗ memRegion (s0.sp - 16#64) 16 ⊢
      stackFrame s0 144 := by
  have hstack : stackFrame s0 144 =
      stackFrame sm 64 ∗ memRegion (s0.sp - 80#64) 64 ∗ memRegion (s0.sp - 16#64) 16 := by
    simp only [stackFrame, hsp]
    rw [show s0.sp - 80#64 - 64#64 = s0.sp - 144#64 by bv_arith]
    rw [memRegion_split (s0.sp - 144#64) 64 80 (by decide)]
    rw [show s0.sp - 144#64 + 64#64 = s0.sp - 80#64 by bv_arith]
    rw [memRegion_split (s0.sp - 80#64) 64 16 (by decide)]
    rw [show s0.sp - 80#64 + 64#64 = s0.sp - 16#64 by bv_arith]
  apply Entails.trans (sepConj_mono_left (tierCAllocatorMetaSaved_region sm.sp saved))
  rw [hstack, hsp]
  exact Entails.of_eq (by ac_rfl)

/-- Original initialized exhausted entry with brk already disabled, through
the complete real reserve/promotion/activation/RET. The original 144-byte
scratch, process/ABI and errno cell are restored with full successor core.
Local gap/page bounds are internal obligations for reviewed caller resources;
neither allocation-success nor fresh-batch disjointness is assumed. -/
theorem tierCAllocatorVm_meta_reserve_from_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (hneg : st.ctx.brk = -1#64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpage : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ mb : BitVec 64,
        mb.toNat + len ≤ 2^48 ∧ sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = (((s0.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm ∧ s0.mem.canMap mb len = true ∧
        s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
        MallocngNoOrphanMappings (dynamicRootRegions st)
          (dynamicRootRegions (tierCAllocatorMetaAfterReserve st mb)) s0.mem sf.mem ∧
        (Q ⊢ stackFrame s0 144 ∗ (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterReserve st mb) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))) := by
  dsimp only
  have hpref := tierCAllocatorVm_meta_exhausted_entry s0 inflight γ brkStart liveCost peakCost st
    hw hinit hfree hbump hcount hpc hrun hsp hcl
  simp only [hneg, ↓reduceIte] at hpref
  have hstack : stackFrame s0 144 = stackFrame s0 128 ∗ memRegion (s0.sp - 144#64) 16 := by
    simp only [stackFrame]
    rw [memRegion_split (s0.sp - 144#64) 16 128 (by decide)]
    rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
    exact sepConj_comm _ _
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaExhaustedPl25.base + 324#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hpref
    (F := memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ?_)
  · rw [hstack]; sep_entail
  · intro sm Q hpcm hrunm ⟨⟨_, h20m, _, _, h24m, _, hspm, hspam,
      hcsm, hprocm, hpermm, hphysm, hbrkm⟩, he⟩
    apply SepWP.weaken_pre (sepConj_mono_left he)
    apply SepWP.done hpcm hrunm
    intro hclm
    have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk liveCost peakCost st := by
      rwa [hbrkm]
    have hgapM := tierCAllocatorVm_gap_of_perm hpermm hgap
    have hpageM : 4096 ≤ sm.physMemAvail := by rwa [hphysm]
    have hcall := SepWP.of_sameHooks
      (P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (Q := tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaExhaustedPC25, tierCMetaMapPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_reserve_complete sm s0 inflight γ brkStart liveCost peakCost st errno
        hwM hinflight hinit hfree hbump hcount hneg hpcm hrunm hspam hclm h20m h24m hgapM hpageM)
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
    · rw [hwrap]
      simp only [hspm, hbrkm, hprocm.2.2.1]
      sep_entail
    · intro sf Qf _ _ ⟨Qr, ⟨mb, hfitf, h0f, hspf, hcsf, hprocf, hbrkf, hconservef, hpermf, hcanf, hphysf, her⟩, heframe⟩
      have hcsPrefix : CalleeSavedPreserved s0 (tierCAllocatorMetaRestored sm s0) := by
        rcases hcsm with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
        exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm,
          g.symm, h.symm, i.symm, j.symm, k.symm, l.symm⟩
      have hconservem : physPlusRw sm = physPlusRw s0 := by
        unfold physPlusRw
        rw [hphysm, rwBytes_congr (congrFun hpermm)]
      have hpermFinal : sf.mem.perm =
          (((s0.mem.mapZero mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))).setPermNonFrozen
            mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm := by
        rw [hpermf]
        funext a
        simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, hpermm]
      refine ⟨mb, hfitf, h0f, by rw [hspf, hspm]; bv_arith,
        CalleeSavedPreserved.trans hcsPrefix hcsf, MallocngProcPreserved.trans hprocm hprocf,
        hbrkf.trans hbrkm, hconservef.trans hconservem, hpermFinal,
        by simpa only [Memory.canMap_congr hpermm] using hcanf,
        (by rwa [hphysm] at hphysf),
        tierCAllocatorMetaAfterReserve_no_orphans hw hinflight hfree hbump hcount mb hfitf
          s0.mem sf.mem hpermFinal, ?_⟩
      apply Entails.trans heframe
      apply Entails.trans (sepConj_mono_left her)
      apply Entails.trans (Q :=
        (tierCAllocatorMetaSaved sm.sp s0 ∗ stackFrame sm 64 ∗ memRegion (s0.sp - 16#64) 16) ∗
        (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
        MallocngCoreStInflightA (inflight + 1) γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart s0.brk liveCost peakCost (tierCAllocatorMetaAfterReserve st mb) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      · simp only [hspm, hbrkm, hprocm.2.2.1]
        sep_entail
      · exact sepConj_mono_left (tierCAllocatorMetaSaved_reserve_scratch s0 sm s0 hspm)

end CaseStudies.AlloyRlp.Proofs
