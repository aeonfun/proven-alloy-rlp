module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaTransient

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Recover explicit pending intervals from the real prefix's mapping-delta
certificate. The same intervals account for mapped coverage and RW coverage;
no new concrete allocator roots or successful-allocation premises are created. -/
theorem tierCAllocatorMeta_prefix_pending (h : HeapContext) (sInit before current : State)
    (ivs : List (BitVec 64 × Nat)) (k bound : Nat)
    (hcover : HeapRwCover sInit.mem before.mem ivs)
    (hmapped : ∀ a, (before.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hupgrade : HeapRwUpgrade before.mem current.mem ivs)
    (hdelta : MallocngMappedDelta k bound before.mem current.mem) :
    ∃ pending : List (BitVec 64 × Nat),
      pending.length ≤ k ∧ (pending.map Prod.snd).sum ≤ bound ∧
      HeapRwCover sInit.mem current.mem (ivs ++ pending) ∧
      (∀ a, (current.mem.perm a).mapped = true →
        MallocngInIntervals (h.staticIvs ++ (ivs ++ pending)) a) := by
  obtain ⟨pending, hl, hs, hc⟩ := hdelta
  refine ⟨pending, hl, hs, ?_, ?_⟩
  · intro a hrw
    have hmap : (current.mem.perm a).mapped = true := by rw [hrw]; rfl
    rcases hc a hmap with hold | ⟨iv, hiv, hin⟩
    · rcases hupgrade a hold hrw with holdrw | ⟨iv, hiv, hin⟩
      · rcases hcover a holdrw with hi | ⟨iv, hiv, hin⟩
        · exact Or.inl hi
        · exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
      · exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
    · exact Or.inr ⟨iv, List.mem_append_right _ hiv, hin⟩
  · intro a hm
    rcases hc a hm with hold | ⟨iv, hiv, hin⟩
    · obtain ⟨iv, hiv, hin⟩ := hmapped a hold
      rcases List.mem_append.mp hiv with hstatic | hdyn
      · exact ⟨iv, List.mem_append_left _ hstatic, hin⟩
      · exact ⟨iv, List.mem_append_right _ (List.mem_append_left _ hdyn), hin⟩
    · exact ⟨iv, List.mem_append_right _ (List.mem_append_right _ hiv), hin⟩

end CaseStudies.AlloyRlp.Proofs
