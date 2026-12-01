module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaInitializedPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every initialized concrete metadata entry through full RET: arbitrary
free lists, bump range, protected available page, first-brk success/rejection
and disabled-brk reserve. Original reviewed resources and actual current
invariants discharge all real page/gap exhaustion obligations. The returned
current cover indexes the very same rebuilt concrete core, and a full step
reserve remains for the enclosing allocation. No allocator premise is used. -/
theorem tierCAllocatorVm_meta_initialized [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart) (hinit : st.ctx.initDone = 1#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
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
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  let P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)
  have hres := tierCAllocator_current_step_reserve h n sInit s0 b ivs
    hf hcost hsum hconserve hcover
  have hpageBound := tierCAllocator_page_le_step_reserve h n
  have hpage : 4096 ≤ s0.physMemAvail := by omega
  by_cases hsource : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64 ∨
      st.ctx.availMetaAreaCount ≠ 0#64
  · have hcall := SepWP.of_sameHooks (P := P)
      (Q := tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (by intro pc; simp only [P, tierCMetaExhaustedPC25, tierCMetaAvailablePC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hcl 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_sources s0 inflight γ brkStart b ivs st hw hi hinflight hinit
        hsource hpc hrun hsp hcl hpage)
    let F := memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
    have hcallF := heapVecU8_frame hcall (F := F)
    have hstack : stackFrame s0 144 = stackFrame s0 128 ∗ memRegion (s0.sp - 144#64) 16 := by
      simp only [stackFrame]
      rw [memRegion_split (s0.sp - 144#64) 16 128 (by decide)]
      rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
      exact sepConj_comm _ _
    have hmF : s0.mem ⊨ ((stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ∗ F) ∗ R :=
      Satisfies.of_entails hm (by dsimp only [F]; rw [hstack]; sep_entail)
    obtain ⟨sf, hs, hnormal | hoom⟩ := (SepWP.to_reaches_pc hcallF hmF)
      ((hcl 25 (by decide)).of_base_code rfl rfl)
    · rcases hnormal with ⟨hpcf, hrunf, Qf, hmf, Qr, hp, heframe⟩
      obtain ⟨ivsf, hpi⟩ := tierCAllocatorMetaSourcePost_initialized
        s0 sf inflight γ brkStart b ivs st errno Qr hi hp
      have hpi' := tierCAllocatorMetaInitializedPost_mono hpi heframe
      have ⟨hc, hcov⟩ := tierCAllocatorMetaInitializedPost_cover sInit s0 sf inflight γ brkStart
        b ivs st errno ivsf Qf hconserve hcover hpi'
      obtain ⟨_, _, _, _, _, hr⟩ := tierCAllocatorMetaSourcePost_reserve
        h n sInit s0 sf inflight γ brkStart b ivs st Qr hf hcost hsum hconserve hcover hp
      exact ⟨sf, hs, hpcf, hrunf, ivsf, Qf, hmf, hpi', hc, hcov, by omega⟩
    · exact False.elim (not_satisfies_false_sepConj hoom.2)
  · have hfree : st.freeMetas = [] := Classical.byContradiction fun hn => hsource (Or.inl hn)
    have hcounter : st.ctx.availMetaCount = 0#64 :=
      Classical.byContradiction fun hn => hsource (Or.inr (Or.inl hn))
    have hcount0 : st.ctx.availMetaAreaCount = 0#64 :=
      Classical.byContradiction fun hn => hsource (Or.inr (Or.inr hn))
    have hbump : st.bumpMetas = [] := by
      rcases hw.free_bump_metas_wf.2.2.1 with hz | ⟨hpos, _⟩
      · exact hz.2
      · rw [hcounter] at hpos
        contradiction
    by_cases hneg : st.ctx.brk = BitVec.allOnes 64
    · have hgeom := tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount0
      have hsize := tierCAllocatorMetaReserve_step_bound hw hi hinflight hfree hbump hcount0 h n hcount
      have hgap := tierCAllocator_current_gap h n sInit s0 b ivs
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hf hcost hcount hi.2.2.2.1 hsum hmapped
        (by have := hgeom.2.2.1; omega) hgeom.2.2.2.2.1 (by omega)
      have hcall := tierCAllocatorVm_meta_reserve_from_entry s0 inflight γ brkStart
        b.liveCost b.peakCost st errno hw hinflight hinit hfree hbump hcount0 hneg
        hpc hrun hsp hcl hgap hpage
      obtain ⟨sf, hs, hnormal | hoom⟩ := (SepWP.to_reaches_pc hcall hm)
        ((hcl 25 (by decide)).of_base_code rfl rfl)
      · rcases hnormal with ⟨hpcf, hrunf, Qf, hmf, mb, hfit, h0, hspf, hcs, hproc,
          hbrk, hc, hperm, hcan, hphys, hno, he⟩
        let after := tierCAllocatorMetaAfterReserve st mb
        let ivsf := dynamicRootRegions after
        have hup := tierCAllocatorMetaReserve_upgrade s0.mem sf.mem mb _ ivs hgeom.2.2.1 hcan hperm
        have hpi : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Qf := by
          refine ⟨after, (by constructor <;> rfl), rfl, tierCAllocatorMetaAppend_count hw hi hinflight hfree hbump (mb + 4096#64),
            rfl, rfl, ?_, hspf, hcs, hproc, hc, hup, ?_, ?_⟩
          · rw [h0]; rfl
          · simpa only [hi.2.2.1] using hno
          · rw [hbrk, h0]
            exact he
        have ⟨hcf, hcovf⟩ := tierCAllocatorMetaInitializedPost_cover sInit s0 sf inflight γ brkStart
          b ivs st errno ivsf Qf hconserve hcover hpi
        exact ⟨sf, hs, hpcf, hrunf, ivsf, Qf, hmf, hpi, hcf, hcovf, by omega⟩
      · exact False.elim (not_satisfies_false_sepConj hoom.2)
    · obtain ⟨sf, hs, hpcf, hrunf, hret | hfallback⟩ :=
        tierCAllocatorVm_meta_grow_fallback_resources h n sInit s0 inflight γ brkStart b ivs st errno
          hw hi hinflight hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl
          hf hcost hcount hsum hconserve hcover hmapped R hm
      · rcases hret with ⟨Qr, hmf, hp, hc, hcov, hr⟩
        obtain ⟨ivsf, hpi⟩ := tierCAllocatorMetaBrkReturnPost_initialized s0 sf inflight γ brkStart
          b ivs st errno Qr hw hi hinflight hfree hbump hp
        let Qf := Qr ∗ memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
        have hmf' : sf.mem ⊨ Qf ∗ R := Satisfies.of_entails hmf (by dsimp only [Qf]; sep_entail)
        have ⟨hcf, hcovf⟩ := tierCAllocatorMetaInitializedPost_cover sInit s0 sf inflight γ brkStart
          b ivs st errno ivsf Qf hconserve hcover hpi
        exact ⟨sf, hs, hpcf, hrunf, ivsf, Qf, hmf', hpi, hcf, hcovf, hr⟩
      · rcases hfallback with ⟨Qf, hmf, hp, mb, h0, hc, hcov, hr⟩
        obtain ⟨ivsf, hpi⟩ := tierCAllocatorMetaFallbackPost_initialized s0 sf inflight γ brkStart
          b ivs st errno Qf hw hi hinflight hfree hbump hcount0 hp
        have ⟨hcf, hcovf⟩ := tierCAllocatorMetaInitializedPost_cover sInit s0 sf inflight γ brkStart
          b ivs st errno ivsf Qf hconserve hcover hpi
        exact ⟨sf, hs, hpcf, hrunf, ivsf, Qf, hmf, hpi, hcf, hcovf, hr⟩

end CaseStudies.AlloyRlp.Proofs
