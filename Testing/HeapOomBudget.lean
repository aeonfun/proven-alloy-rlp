import CaseStudies.AlloyRlp.Proofs.HeapOomPrefix
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import VerifiedLibraries.Mallocng.Proofs.Top
import CaseStudies.AlloyRlp.Theorems.SpecStrengtheningTierB
import CaseStudies.AlloyRlp.Testing.StaleTierBTargets

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/-- The old alternative is retained exactly as a historical test target. -/
example (mpl : MultiPlacement) (h : HeapContext) (n : Nat) (s0 sf : State) :
    HeapAllocatorTerminalOom mpl h n s0 sf → StaleHeapAllocatorTerminalOom mpl h n s0 sf :=
  HeapAllocatorTerminalOom_strengthens mpl h n s0 sf

/-- The complete contract refines the preserved historical contract, including
its normal postcondition and all four terminal outcome cases. -/
example (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (R : SepProp) (s0 sf : State) :
    SubroutineOutcome (heapCallSpec mpl h args bytes initial width result) m R s0 sf →
      SubroutineOutcome (staleHeapCallSpec mpl h args bytes initial width result) m R s0 sf :=
  heapCallSpec_strengthens mpl h args bytes initial width result m R s0 sf

/-- At the real failing allocator entry, the very heap that indexes OOM's
peak counter bounds cumulative live bytes and blocks. The roots also bound
all retained allocator mappings, including earlier successful allocations. -/
example (mpl : MultiPlacement) (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (n : Nat) (s0 sf : State) (ho : HeapAllocatorTerminalOom mpl h n s0 sf) :
    ∃ (sc : State) (request : Nat) (budget : MallocngBudget)
      (ivs : List (BitVec 64 × Nat)),
      Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
      MallocngOomCond Syscall.standard request budget.peakCount sc sf ∧
      sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
        h.tp h.brkStart budget ivs sc ∧
      budget.liveCost ≤ heapPeakCost h n ∧ budget.peakCost ≤ heapPeakCost h n ∧
      budget.liveCount ≤ heapPeakCount h ∧ budget.peakCount ≤ heapPeakCount h ∧
      ivs.length ≤ 48 + 2 * heapPeakCount h ∧
      (ivs.map Prod.snd).sum ≤
        MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n := by
  obtain ⟨sc, request, peak, hs, _, _, _, hp, ho, hb⟩ := ho
  obtain ⟨budget, ivs, he, hpeak, hlive, hcost, hpeakCost, hlen, hsum⟩ :=
    heapAllocatorBudgetAtEntry_live_bounds mpl h facts n peak s0 sc hb
  refine ⟨sc, request, budget, ivs, hs, ?_, he, hcost, hpeakCost,
    Nat.le_trans hlive hp, ?_, ?_, hsum⟩
  · simpa only [hpeak] using ho
  · simpa only [hpeak] using hp
  · omega

/-- The prefix bound is on actual mapped bytes, including all prior growth
calls; it cannot be supplied just by choosing a small existential budget. -/
example (mpl : MultiPlacement) (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (n : Nat) (s0 sf : State) (ho : HeapAllocatorTerminalOom mpl h n s0 sf) :
    MallocngMappedDelta (64 + 2 * heapPeakCount h)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n +
        MallocngStepBound (heapMaxRequest n + MaxAlignedAllocAlign) (heapPeakCount h))
      s0.mem sf.mem := by
  obtain ⟨_, _, _, hb⟩ := heapAllocatorTerminalOom_mapped_prefix_bound mpl h facts n s0 sf ho
  exact hb

/-- At the public concrete interface, the footprint law is proved rather
than an additional theorem premise. -/
example (mpl : MultiPlacement) (ctx : HeapContext) (n : Nat) (s0 sf : State)
    (ho : HeapAllocatorTerminalOom mpl { ctx with iface := mallocngIface } n s0 sf) :
    MallocngMappedDelta (64 + 2 * heapPeakCount ctx)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost ctx n +
        MallocngStepBound (heapMaxRequest n + MaxAlignedAllocAlign) (heapPeakCount ctx))
      s0.mem sf.mem := by
  have facts : MallocngIfaceFacts mallocngIface := by
    rw [allocatorInterface_upstream]
    exact VerifiedLibraries.Mallocng.mallocngIfaceFacts_ok
  obtain ⟨_, _, _, hb⟩ := heapAllocatorTerminalOom_mapped_prefix_bound mpl
    { ctx with iface := mallocngIface } facts n s0 sf ho
  exact hb

end CaseStudies.AlloyRlp.Testing
