module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocSmall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- A real no-orphan transition transports the old RW cover to the exact
returned roots when instructions retain the permission map. -/
theorem heapRwCover_noOrphan_perm (initial before after : Memory)
    (ivs roots : List (BitVec 64 × Nat))
    (hp : after.perm = before.perm)
    (hc : HeapRwCover initial before ivs)
    (hn : MallocngNoOrphanMappings ivs roots before after) :
    HeapRwCover initial after roots := by
  intro a ha
  rcases hc a (by simpa only [hp] using ha) with h | h
  · exact Or.inl h
  · exact Or.inr (hn a (by simp [ha, Option.mapped]) (Or.inr h))

/-- Static-or-dynamic mapped coverage follows those same returned roots;
no unrelated model or interval bound is assumed. -/
theorem heapMappedCover_noOrphan_perm (before after : Memory)
    (staticIvs ivs roots : List (BitVec 64 × Nat))
    (hp : after.perm = before.perm)
    (hc : ∀ a, (before.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs) a)
    (hn : MallocngNoOrphanMappings ivs roots before after) :
    ∀ a, (after.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a := by
  intro a ha
  obtain ⟨iv, hiv, hlen⟩ := hc a (by simpa only [hp] using ha)
  rcases List.mem_append.mp hiv with hs | hd
  · exact ⟨iv, List.mem_append_left _ hs, hlen⟩
  · obtain ⟨iv', hiv', hlen'⟩ := hn a ha (Or.inr ⟨iv, hd, hlen⟩)
    exact ⟨iv', List.mem_append_right _ hiv', hlen'⟩

end CaseStudies.AlloyRlp.Proofs
