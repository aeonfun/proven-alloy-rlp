module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Both actual first-brk outcomes return with current physical/RW invariants
and a full step for the enclosing allocation. Original reviewed resources and
current concrete invariants supply the real VA gap and page reserve; neither
is an additional premise of this internal composition theorem. The exact
branch-specific concrete core and complete caller ownership remain available. -/
theorem tierCAllocatorVm_meta_grow_fallback_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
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
      ((∃ Q, sf.mem ⊨ Q ∗
          ((memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗ R) ∧
          tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q ∧
          physPlusRw sf = physPlusRw sInit ∧
          HeapRwCover sInit.mem sf.mem (dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk)) ∧
          tierCFundingStepReserve h n ≤ sf.physMemAvail) ∨
       (∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaFallbackPost s0 inflight γ brkStart b st errno sf Q ∧
          ∃ mb : BitVec 64,
            sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
            physPlusRw sf = physPlusRw sInit ∧
            HeapRwCover sInit.mem sf.mem (dynamicRootRegions
              (tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb)) ∧
            tierCFundingStepReserve h n ≤ sf.physMemAvail)) := by
  have hcount0 := (hw.brk_mode_wf.1 ⟨hinit, hneg⟩).2.2.1
  have hgeom := tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount0
  have hsize := tierCAllocatorMetaReserve_step_bound hw hi hinflight hfree hbump hcount0 h n hcount
  have hgap := tierCAllocator_current_gap h n sInit s0 b ivs
    (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hf hcost hcount hi.2.2.2.1 hsum hmapped
    (by have := hgeom.2.2.1; omega) hgeom.2.2.2.2.1 (by omega)
  have hpage := tierCAllocator_current_page_reserve h n sInit s0 b ivs
    hf hcost hsum hconserve hcover
  obtain ⟨sf, hs, hpcf, hrunf, hret | hfallback⟩ :=
    tierCAllocatorVm_meta_grow_fallback_complete s0 inflight γ brkStart b ivs st errno
      hw hi hinflight hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl hgap hpage R hm
  · rcases hret with ⟨Q, hmem, hp⟩
    obtain ⟨hc, hcov, _, _, hr⟩ := tierCAllocatorMetaBrkReturnPost_resources
      h n sInit s0 sf inflight γ brkStart b ivs st Q hi hf hcost hsum hconserve hcover hp
    exact ⟨sf, hs, hpcf, hrunf, Or.inl ⟨Q, hmem, hp, hc, hcov, hr⟩⟩
  · rcases hfallback with ⟨Q, hmem, hp⟩
    obtain ⟨mb, h0, hc, hcov, _, _, _, hr⟩ := tierCAllocatorMetaFallbackPost_resources
      h n sInit s0 sf inflight γ brkStart b ivs st errno Q hw hi hinflight hfree hbump hcount0
        hf hcost hsum hconserve hcover hp
    exact ⟨sf, hs, hpcf, hrunf, Or.inr ⟨Q, hmem, hp, mb, h0, hc, hcov, hr⟩⟩

end CaseStudies.AlloyRlp.Proofs
