module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Hook-free standard-handler execution is the actual Tier C memory-fetch
view, including the stock allocator instructions fetched at their real PCs. -/
theorem nestedAllocator_prefix_steps [RlpTierCHeapPlaced]
    {P : Program} {s0 sc : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sc) :
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sc := by
  apply Steps.of_sameHooks (Q := P) _ hs he
  intro pc
  rw [hn pc, MultiPlacedLib.externAt?_blockProgram_none]

/-- Internal exact stock OOM at a reachable descriptor-growth malloc/realloc
entry. This is not an extra outcome in the reviewed Tier C contract. -/
def NestedOuterGrowthOom [RlpTierCHeapPlaced] (request peak : Nat)
    (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = nestedMpl.base 22 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = nestedMpl.base 30 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    MallocngOomCond Syscall.standard request peak sc sf

theorem nestedOuterGrowthOom_prefix [RlpTierCHeapPlaced] {request peak : Nat}
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sm) (ho : NestedOuterGrowthOom request peak sm sf) :
    NestedOuterGrowthOom request peak s0 sf := by
  rcases ho with ⟨sc, hc, hr, hp, ho⟩
  exact ⟨sc, (nestedAllocator_prefix_steps hn hsvc hs).trans hc, hr, hp, ho⟩

end CaseStudies.AlloyRlp.Proofs
