module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual successful MAYMOVE permission transition transports current
RW and static/dynamic mapped covers to precisely the returned environment
roots. The new destination was free after retiring the owned old root. -/
theorem remap_current_resources {initial before after : Memory}
    {oldAddr newAddr : BitVec 64} {oldLen newLen : Nat}
    (staticIvs oldRoots roots : List (BitVec 64 × Nat))
    (hp : after.perm = (before.remapRw oldAddr oldLen newAddr newLen).perm)
    (hcan : (before.unmapNonFrozen oldAddr oldLen).canMap newAddr newLen = true)
    (hold : ∀ a, InRegion oldAddr oldLen a → MallocngInIntervals oldRoots a)
    (hNo : MallocngNoOrphanMappings oldRoots roots before after)
    (hc : HeapRwCover initial before oldRoots)
    (hm : ∀ a, (before.perm a).mapped = true → MallocngInIntervals (staticIvs ++ oldRoots) a) :
    HeapRwCover initial after roots ∧
    (∀ a, (after.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) := by
  have hNew : ∀ a, InRegion newAddr newLen a → (after.perm a).mapped = true →
      MallocngInIntervals roots a := by
    intro a ha hma
    apply hNo a hma
    unfold Memory.canMap at hcan
    rw [Memory.allPerm_iff] at hcan
    have hu := hcan (a - newAddr).toNat ha
    have he : newAddr + BitVec.ofNat 64 (a - newAddr).toNat = a := by bv_omega
    rw [he] at hu
    change (!((before.unmapNonFrozen oldAddr oldLen).perm a).mapped) = true at hu
    rw [Bool.not_eq_true'] at hu
    rw [Memory.perm_unmapNonFrozen] at hu
    split at hu
    · rename_i ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact Or.inr (hold a ht.1)
    · exact Or.inl hu
  have hBefore : ∀ a, ¬ InRegion newAddr newLen a →
      (after.perm a).mapped = true → (before.perm a).mapped = true := by
    intro a hn ha
    change ¬ (a - newAddr).toNat < newLen at hn
    rw [hp, Memory.perm_remapRw_raw] at ha
    split at ha
    · exact ha
    · try simp only [hn, ↓reduceIte] at ha
      split at ha
      · simp [Option.mapped] at ha
      · exact ha
  constructor
  · intro a ha
    by_cases hn : InRegion newAddr newLen a
    · exact Or.inr (hNew a hn (by simp [ha, Option.mapped]))
    · have hb : before.perm a = some Perm.rw := by
        change ¬ (a - newAddr).toNat < newLen at hn
        rw [hp, Memory.perm_remapRw_raw] at ha
        split at ha
        · exact ha
        · try simp only [hn, ↓reduceIte] at ha
          split at ha
          · contradiction
          · exact ha
      rcases hc a hb with hi | hi
      · exact Or.inl hi
      · exact Or.inr (hNo a (by simp [ha, Option.mapped]) (Or.inr hi))
  · intro a ha
    by_cases hn : InRegion newAddr newLen a
    · obtain ⟨iv, hiv, hr⟩ := hNew a hn ha
      exact ⟨iv, List.mem_append_right _ hiv, hr⟩
    · obtain ⟨iv, hiv, hr⟩ := hm a (hBefore a hn ha)
      rcases List.mem_append.mp hiv with hs | hd
      · exact ⟨iv, List.mem_append_left _ hs, hr⟩
      · obtain ⟨iv', hiv', hr'⟩ := hNo a ha (Or.inr ⟨iv, hd, hr⟩)
        exact ⟨iv', List.mem_append_right _ hiv', hr'⟩

end CaseStudies.AlloyRlp.Proofs
