module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLocalAll
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPendingCover

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Complete real metadata call after an enclosing allocator prefix with
pending user mappings. Actual prefix permission/conservation/delta facts and
the original reviewed allowance derive every local physical/VA obligation.
The pending intervals remain separate from the concrete successor roots and
propagate exact current coverage. No independent success or allocator premise. -/
theorem tierCAllocatorVm_meta_pending_call [RlpTierCHeapPlaced]
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (h : HeapContext) (n : TierCFundingProfile) (sInit before s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (k bound : Nat)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem before.mem ivs)
    (hmapped : ∀ a, (before.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hupgrade : HeapRwUpgrade before.mem s0.mem ivs)
    (hdelta : MallocngMappedDelta k bound before.mem s0.mem)
    (hk : k ≤ 16) (hbound : bound + 8192 ≤ tierCFundingStepReserve h n) :
    SepWP P (s0.readReg64 .lr) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf pending : List (BitVec 64 × Nat),
        tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q ∧
        pending.length ≤ k ∧ (pending.map Prod.snd).sum ≤ bound ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem (ivsf ++ pending) ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (h.staticIvs ++ (ivsf ++ pending)) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  have hr := tierCAllocatorMeta_pending_physical h n sInit before s0 b ivs k bound
    hf hcost hsum hcover hupgrade hdelta hconserve hbound
  obtain ⟨pending, hlen, hsumP, hcovP, hmapP⟩ := tierCAllocatorMeta_prefix_pending h sInit before s0
    ivs k bound hcover hmapped hupgrade hdelta
  have hgap : st.freeMetas = [] → st.bumpMetas = [] → st.ctx.availMetaAreaCount = 0#64 →
      MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) := by
    intro hfree hbump hcount0
    have hgeom := tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount0
    have hsize := tierCAllocatorMetaReserve_step_bound hw hi hinflight hfree hbump hcount0 h n hcount
    exact tierCAllocatorMeta_pending_gap h n sInit before s0 b ivs k bound _ hf hcost hcount
      hi.2.2.2.1 hsum hmapped hdelta hk (by omega)
      (by have := hgeom.2.2.1; omega) hgeom.2.2.2.2.1 (by omega)
  apply SepWP.of_sameHooks
    (Q := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
    (by intro pc; rw [hno pc]; simp only [tierCMetaExhaustedPC25, PlacedLib.externAt?_program_rebase_none])
    hsvc.symm ((hcl 25 (by decide)).of_base_code rfl rfl)
  apply SepWP.of_reaches_pc
  intro R hm _hloaded
  obtain ⟨sf, hs, hpcf, hrunf, ivsf, Q, hmf, hp, hdebit⟩ :=
    tierCAllocatorVm_meta_local s0 inflight γ brkStart b ivs st errno hw hi hinflight
      hbrkStart hpc hrun hsp hcl hgap hr.1 R hm
  have hcf : physPlusRw sf = physPlusRw sInit := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hc, _⟩ := hp
    exact hc.trans hconserve
  exact ⟨sf, hs, Or.inl ⟨hpcf, hrunf, Q, hmf, ivsf, pending, hp, hlen, hsumP, hcf,
    tierCAllocatorMetaInitializedPost_pending_cover hp hcovP,
    tierCAllocatorMetaInitializedPost_pending_mapped hp hmapP,
    Nat.le_trans hr.2.2 hdebit⟩⟩

end CaseStudies.AlloyRlp.Proofs
