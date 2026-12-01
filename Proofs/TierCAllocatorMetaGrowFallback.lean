module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original first-brk entry now returns on both real kernel outcomes:
successful growth returns directly and rejected growth takes the complete
reserve/promotion/activation fallback. Original scratch and errno ownership
are retained in either outcome, under an arbitrary spatial frame. The local
gap/page obligations exclude only the actual VM exhaustion alternatives. -/
theorem tierCAllocatorVm_meta_grow_fallback_complete [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpage : 4096 ≤ s0.physMemAvail)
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
          tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q) ∨
       (∃ Q, sf.mem ⊨ Q ∗ R ∧
          tierCAllocatorMetaFallbackPost s0 inflight γ brkStart b st errno sf Q)) := by
  have hstack : stackFrame s0 144 =
      stackFrame s0 128 ∗ memRegion (s0.sp - 144#64) 16 := by
    simp only [stackFrame]
    rw [memRegion_split (s0.sp - 144#64) 16 128 (by decide)]
    rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
    exact sepConj_comm _ _
  let F := memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
  have hm' := Satisfies.of_entails hm (show _ ⊢
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ∗ (F ∗ R) by
    rw [hstack]; dsimp only [F]; sep_entail)
  obtain ⟨sm, hs, hret | hreserve | hoom⟩ :=
    tierCAllocatorVm_meta_grow_complete s0 inflight γ brkStart b ivs st hw hi hinflight
      hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl (F ∗ R) hm'
  · rcases hret with ⟨hpcm, hrunm, Q, hmem, hp⟩
    exact ⟨sm, hs, hpcm, hrunm, Or.inl ⟨Q, hmem, hp⟩⟩
  · rcases hreserve with ⟨hpcm, hrunm, Q, hmem, hp⟩
    have hcount := (hw.brk_mode_wf.1 ⟨hinit, hneg⟩).2.2.1
    have hcall := tierCAllocatorVm_meta_reserve_after_reject s0 sm inflight γ brkStart b ivs st errno
      hw hi hinflight hinit hfree hbump hcount hpcm hrunm hsp
      (hcl.of_keepsFrozen hs.keepsFrozen) hgap hpage Q hp
    have hmem' : sm.mem ⊨ (Q ∗ memRegion (s0.sp - 144#64) 16 ∗
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗ R :=
      Satisfies.of_entails hmem (by dsimp only [F]; sep_entail)
    obtain ⟨sf, htail, hnormal | hoom⟩ := (SepWP.to_reaches_pc hcall hmem')
      (((hcl.of_keepsFrozen hs.keepsFrozen) 25 (by decide)).of_base_code rfl rfl)
    · rcases hnormal with ⟨hpcf, hrunf, Qf, hmf, hpf⟩
      exact ⟨sf, hs.trans htail, hpcf, hrunf, Or.inr ⟨Qf, hmf, hpf⟩⟩
    · exact False.elim (not_satisfies_false_sepConj hoom.2)
  · simp only [tierCAllocatorMetaGrowthEntryOom, satisfies_pure_sepConj] at hoom
    obtain ⟨_, hphys, _, _, _, hshort, _⟩ := hoom.2.1
    omega

end CaseStudies.AlloyRlp.Proofs
