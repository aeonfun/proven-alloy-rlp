module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmUpgrade

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Activating a page inside a fresh reservation cannot promote any byte
which was mapped before that reservation. Freshness comes from the actual
mmap sanitizer; the intermediate memory may contain arbitrary other permissions. -/
theorem raw_rw_upgrade_after_reserve (before middle after : Memory)
    (base : BitVec 64) (len : Nat) (ivs : List (BitVec 64 × Nat))
    (hfresh : before.canMap base len = true)
    (hperm : middle.perm =
      ((before.mapZero base len).setPermNonFrozen base len Perm.protNone).perm)
    (hcover : ∀ a, MallocngInIntervals ivs a → InRegion base len a)
    (hup : HeapRwUpgrade middle after ivs) :
    HeapRwUpgrade before after [] := by
  intro a hm hr
  have hout : ¬ InRegion base len a := by
    intro hin
    have hn := Memory.unmapped_of_canMap hfresh hin
    rw [hn] at hm
    contradiction
  have hsame : middle.perm a = before.perm a := by
    rw [hperm, Memory.perm_setPermNonFrozen, Memory.perm_mapZero]
    have hn : ¬ (a - base).toNat < len := hout
    simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hmM : (middle.perm a).mapped = true := by rwa [hsame]
  rcases hup a hmM hr with hold | hin
  · exact Or.inl (hsame ▸ hold)
  · exact (hout (hcover a hin)).elim

/-- The first metadata page after the reservation's guard lies within
its actual reservation, with modular address arithmetic retained. -/
theorem raw_meta_page_in_reserve (base a : BitVec 64) (len : Nat)
    (hlen : 8192 ≤ len) (ha : InRegion (base + 4096#64) 4096 a) :
    InRegion base len a := by
  have hsplit := IsBlock.inRegion_append (a := base) (n := 4096) (k := 4096)
    (x := a) rfl (by decide)
  have hin : InRegion base 8192 a := hsplit.1.mpr (Or.inr ha)
  exact Nat.lt_of_lt_of_le hin hlen

theorem raw_meta_activation_after_reserve (before middle after : Memory)
    (base : BitVec 64) (len : Nat) (hlen : 8192 ≤ len)
    (hfresh : before.canMap base len = true)
    (hperm : middle.perm =
      ((before.mapZero base len).setPermNonFrozen base len Perm.protNone).perm)
    (hup : HeapRwUpgrade middle after [(base + 4096#64, 4096)]) :
    HeapRwUpgrade before after [] := by
  refine raw_rw_upgrade_after_reserve before middle after base len _ hfresh hperm ?_ hup
  intro a hin
  obtain ⟨iv, hiv, ha⟩ := hin
  simp only [List.mem_singleton] at hiv
  subst iv
  exact raw_meta_page_in_reserve base a len hlen ha

end CaseStudies.AlloyRlp.Proofs.Raw
