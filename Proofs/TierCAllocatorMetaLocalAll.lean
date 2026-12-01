module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLocal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Every original metadata entry under only local actual page/gap reserves,
including pending user mappings framed outside the concrete metadata roots.
All initialization and syscall outcomes run to full return. -/
theorem tierCAllocatorVm_meta_local [RlpTierCHeapPlaced]
    (s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : st.freeMetas = [] → st.bumpMetas = [] → st.ctx.availMetaAreaCount = 0#64 →
      MallocngHasGap s0.mem (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpages : 8192 ≤ s0.physMemAvail)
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
        s0.physMemAvail - 4096 ≤ sf.physMemAvail := by
  rcases hw.initDone_wf with hzero | hone
  · obtain ⟨hc, _, _, _, _, _, hfree, hbump, _, _, _, _⟩ := hw.initZero_wf hzero
    have hcounter : st.ctx.availMetaAreaCount = 0#64 := by rw [hc]; rfl
    have hshift : st.ctx.metaAllocShift = 0#64 := by rw [hc]; rfl
    have hgap0 := hgap hfree hbump hcounter
    simp only [hshift, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at hgap0
    exact tierCAllocatorVm_meta_lazy_return s0 inflight γ brkStart b ivs st errno hw hi hinflight
      hbrkStart hzero hpc hrun hsp hcl hgap0 hpages R hm
  · exact tierCAllocatorVm_meta_initialized_local s0 inflight γ brkStart b ivs st errno
      hw hi hinflight hbrkStart hone hpc hrun hsp hcl hgap hpages R hm

end CaseStudies.AlloyRlp.Proofs
