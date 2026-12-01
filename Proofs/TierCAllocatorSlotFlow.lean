module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSmallClaims
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotSingletonEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The original interval/count invariant survives every actual slot state
transition carrying the already proved AllocSlotStPres evidence. -/
theorem tierCAllocator_slot_counts {sc : Nat} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st after : MallocngSt}
    (hi : MallocngCountIvsWF b ivs st) (hp : AllocSlotStPres sc st after) :
    MallocngCountIvsWF b ivs after := by
  rcases hp with ⟨_, _, _, hCount, hMeta, hRoots, _, _, hGroups⟩
  exact ⟨hi.1, hCount.symm ▸ hi.2.1, hi.2.2.1.trans hRoots.symm, hi.2.2.2.1,
    hMeta.symm ▸ hi.2.2.2.2.1, hGroups _ hi.2.2.2.2.2⟩

/-- The real singleton dequeue changes links only; every claimed slot stays
in its original small class. This internal flow invariant is not a premise
on the public decoder or encoder. -/
theorem tierCSmallClaims_singleton {st : MallocngSt} (hs : TierCSmallClaims st)
    (g : GroupDesc) (sc : Nat) (hg : g ∈ st.groups) :
    TierCSmallClaims (tierCSlotDequeuedSingleton st g sc) := by
  intro u hu hc
  obtain ⟨old, ho, he⟩ := List.mem_map.mp hu
  subst u
  by_cases hm : (old.metaPtr == g.metaPtr) = true
  · simp only [hm, ↓reduceIte] at hc ⊢
    exact hs g hg hc
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hs old ho hc

end CaseStudies.AlloyRlp.Proofs
