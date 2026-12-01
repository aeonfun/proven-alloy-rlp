module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocCopy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Tight alignment sixteen permits exactly zero overhead; the reverse of
the initial-allocation conversion, needed to retain the invariant after resize. -/
theorem tight16_tokenK0 (γ : GhostName) (p : BitVec 64) (n : Nat) :
    MallocngTightBlock γ p n 16 ⊢ MallocngBlockTokenK γ p n 0 := by
  unfold MallocngTightBlock
  apply Entails.sepExists_elim
  intro k
  apply Entails.pure_left
  intro hk
  have he : k = 0 := by omega
  subst k
  exact Entails.refl _

/-- Bytes copied from an actual arbitrary allocation suffix give precisely
the old initialized prefix after the suffix is forgotten. The prefix length
is determined by the public realloc contract. -/
theorem copied_prefix (p : BitVec 64) (orig tail : List (BitVec 8)) (request : Nat)
    (hreq : request < 2^64) :
    (p ↦ₛ (orig ++ tail).take request) ∗
      memRegion (p + BitVec.ofNat 64 ((orig ++ tail).take request).length)
        (request - ((orig ++ tail).take request).length) ⊢
    (p ↦ₛ orig.take request) ∗
      memRegion (p + BitVec.ofNat 64 (orig.take request).length)
        (request - (orig.take request).length) := by
  by_cases h : request ≤ orig.length
  · rw [List.take_append_of_le_length h]
    exact Entails.refl _
  · have hOrig : orig.length < request := by omega
    have hTake : (orig ++ tail).take request = orig ++ tail.take (request - orig.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have hlen : (tail.take (request - orig.length)).length ≤ request - orig.length := by
      simp only [List.length_take]
      omega
    rw [hTake, List.take_of_length_le (by omega : orig.length ≤ request),
      pointsToBytes_append, List.length_append, sepConj_assoc]
    apply Entails.trans (sepConj_mono_right
      (sepConj_mono_left (pointsToBytes_entails_memRegion _ _)))
    have hsum : (tail.take (request - orig.length)).length +
        (request - (orig.length + (tail.take (request - orig.length)).length)) = request - orig.length := by omega
    have hmem := memRegion_split (p + BitVec.ofNat 64 orig.length)
      (tail.take (request - orig.length)).length
      (request - (orig.length + (tail.take (request - orig.length)).length)) (by omega)
    rw [hsum] at hmem
    have hptr : p + BitVec.ofNat 64 orig.length +
        BitVec.ofNat 64 (tail.take (request - orig.length)).length =
        p + BitVec.ofNat 64 (orig.length + (tail.take (request - orig.length)).length) := by bv_arith
    rw [hptr] at hmem
    exact sepConj_mono_right (Entails.of_eq hmem.symm)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
