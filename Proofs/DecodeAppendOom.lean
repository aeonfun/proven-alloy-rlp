module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Memory-fetch execution equality for the actual Tier C image, used only
to retain the real reachable allocator call in internal OOM certificates. -/
theorem appendGrowthOom_prefix_steps {mpl : MultiPlacement} {P : Program} {s0 sc : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard) (he : Steps P s0 sc) :
    Steps (alloyRlpTierCHeapMultiLib.blockProgram mpl 0) s0 sc := by
  apply Steps.of_sameHooks (Q := P) _ hs he
  intro pc
  rw [hn pc, MultiPlacedLib.externAt?_blockProgram_none]

/- Internal composition vocabulary for the allocator's existing abnormal
outcome. The reviewed Tier C contract is unchanged; its final exclusion
obligation is deliberately not discharged by this witness. -/
def AppendGrowthOom (mpl : MultiPlacement) (request peak : Nat)
    (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps (alloyRlpTierCHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 22 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 30 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    MallocngOomCond Syscall.standard request peak sc sf

theorem appendGrowthOom_prefix {mpl : MultiPlacement} {request peak : Nat}
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sm) (ho : AppendGrowthOom mpl request peak sm sf) :
    AppendGrowthOom mpl request peak s0 sf := by
  rcases ho with ⟨sc, hc, hr, hp, ho⟩
  exact ⟨sc, (appendGrowthOom_prefix_steps hn hsvc hs).trans hc, hr, hp, ho⟩


end CaseStudies.AlloyRlp.Proofs
