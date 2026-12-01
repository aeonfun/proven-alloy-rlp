module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Callable complete concrete metadata body for any hook-free caller with
the standard syscall handler. The actual Tier C frozen image discharges
code loading; original reviewed resources exclude only real VM exhaustion.
All successor invariants and caller state are retained for enclosing allocation. -/
theorem tierCAllocatorVm_meta_call [RlpTierCHeapPlaced]
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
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
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
 :
    SepWP P (s0.readReg64 .lr) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf,
        tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  apply SepWP.of_sameHooks
    (Q := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
    (by intro pc; rw [hno pc]; simp only [tierCMetaExhaustedPC25, PlacedLib.externAt?_program_rebase_none])
    hsvc.symm ((hcl 25 (by decide)).of_base_code rfl rfl)
  apply SepWP.of_reaches_pc
  intro R hm _hloaded
  obtain ⟨sf, hs, hpcf, hrunf, ivsf, Q, hmf, hp, hc, hcov, hr⟩ :=
    tierCAllocatorVm_meta_all h n sInit s0 inflight γ brkStart b ivs st errno hw hi hinflight
      hbrkStart hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped R hm
  exact ⟨sf, hs, Or.inl ⟨hpcf, hrunf, Q, hmf, ivsf, hp, hc, hcov,
    tierCAllocatorMetaInitializedPost_mapped hp hmapped, hr⟩⟩

end CaseStudies.AlloyRlp.Proofs
