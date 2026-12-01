module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeMunmapCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- No newly mapped byte can be introduced by the real munmap permission
transition, including bytes frozen outside the separately owned range. -/
theorem mapped_before_of_unmap {before after : Memory} {addr : BitVec 64} {len : Nat}
    (hp : after.perm = (before.unmapNonFrozen addr len).perm) (a : BitVec 64)
    (ha : (after.perm a).mapped = true) : (before.perm a).mapped = true := by
  rw [hp, Memory.perm_unmapNonFrozen] at ha
  split at ha
  · simp [Option.mapped] at ha
  · exact ha

/-- The original-to-successor interval cover returned by nontrivial_free,
combined with the actual munmap result, discharges no-orphan mappings and
transports both current covers to those exact successor roots. -/
theorem retired_current_resources {initial before after : Memory}
    {addr : BitVec 64} {len : Nat}
    (staticIvs oldRoots roots : List (BitVec 64 × Nat))
    (hp : after.perm = (before.unmapNonFrozen addr len).perm)
    (hfree : ∀ a, (a - addr).toNat < len → after.perm a = none)
    (hret : ∀ a, MallocngInIntervals oldRoots a →
      InRegion addr len a ∨ MallocngInIntervals roots a)
    (hc : HeapRwCover initial before oldRoots)
    (hm : ∀ a, (before.perm a).mapped = true → MallocngInIntervals (staticIvs ++ oldRoots) a) :
    MallocngNoOrphanMappings oldRoots roots before after ∧
    HeapRwCover initial after roots ∧
    (∀ a, (after.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) := by
  have hNo : MallocngNoOrphanMappings oldRoots roots before after := by
    intro a ha hOld
    rcases hOld with hnone | hOld
    · have hb := mapped_before_of_unmap hp a ha
      simp [hnone, Option.mapped] at hb
    · rcases hret a hOld with hIn | hIn
      · have hf := hfree a hIn
        simp [hf, Option.mapped] at ha
      · exact hIn
  refine ⟨hNo, ?_, ?_⟩
  · intro a ha
    have hb : before.perm a = some Perm.rw := by
      rw [hp, Memory.perm_unmapNonFrozen] at ha
      split at ha
      · contradiction
      · exact ha
    rcases hc a hb with hi | hi
    · exact Or.inl hi
    · exact Or.inr (hNo a (by simp [ha, Option.mapped]) (Or.inr hi))
  · intro a ha
    obtain ⟨iv, hiv, hr⟩ := hm a (mapped_before_of_unmap hp a ha)
    rcases List.mem_append.mp hiv with hs | hd
    · exact ⟨iv, List.mem_append_left _ hs, hr⟩
    · obtain ⟨iv', hiv', hr'⟩ := hNo a ha (Or.inr ⟨iv, hd, hr⟩)
      exact ⟨iv', List.mem_append_right _ hiv', hr'⟩

end CaseStudies.AlloyRlp.Proofs
