module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSecret

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Open either form of the actual allocator's auxv state into its concrete
snapshot, with an exact reconstruction entailment and all ghost authority in
the owned frame. Untracked eight-byte lists are packed into the same word
actually read by memcpy; no snapshot or input restriction is assumed. -/
theorem tierCAllocatorAuxvState_open (γ : GhostName) (auxv : BitVec 64)
    (snap : Option MallocngAuxvSnap) :
    MallocngAuxvState γ auxv snap ⊢
      ∃∗ pre : List (BitVec 64 × BitVec 64),
      ∃∗ suf : List (BitVec 64 × BitVec 64),
      ∃∗ random : BitVec 64, ∃∗ nullVal : BitVec 64, ∃∗ secret : BitVec 64, ∃∗ K : SepProp,
        ⌜MallocngAuxvConcreteWf auxv pre random suf ∧
          ((auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦₆₄ secret) ∗ K ⊢
              MallocngAuxvState γ auxv snap)⌝ ∗
        (auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦₆₄ secret) ∗ K := by
  cases snap with
  | none =>
    conv =>
      lhs
      unfold MallocngAuxvState MallocngAuxvAt
      simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    apply Entails.sepExists_elim; intro pre
    apply Entails.sepExists_elim; intro suf
    apply Entails.sepExists_elim; intro random
    apply Entails.sepExists_elim; intro nullVal
    apply Entails.sepExists_elim; intro bs
    let G := ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap auxv none)
    conv => lhs; rw [← sepConj_assoc, sepConj_comm G, sepConj_assoc]
    apply Entails.pure_left
    rintro h
    let secret := pack64 (bs.getD 0 0#8) (bs.getD 1 0#8) (bs.getD 2 0#8) (bs.getD 3 0#8)
      (bs.getD 4 0#8) (bs.getD 5 0#8) (bs.getD 6 0#8) (bs.getD 7 0#8)
    have hbytes : ((random + 8#64) ↦ₛ bs) = ((random + 8#64) ↦₆₄ secret) := by
      have ht : (bs.drop 0).take 8 = bs := by
        rw [List.drop_zero, List.take_of_length_le (by have := h.2.2.2.2.2; omega)]
      simpa only [ht] using pointsToBytes_take8_eq_pointsTo64 (random + 8#64) bs 0
        (by have := h.2.2.2.2.2; omega)
    have hrestore :
        (auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦₆₄ secret) ∗ G ⊢
          MallocngAuxvState γ auxv none := by
      conv => rhs; unfold MallocngAuxvState
      apply Entails.trans (Q := G ∗
        ((auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦ₛ bs)))
      · rw [hbytes]; exact Entails.of_eq (by ac_rfl)
      · apply sepConj_mono_right
        unfold MallocngAuxvAt
        apply Entails.sepExists_right pre
        apply Entails.sepExists_right suf
        apply Entails.sepExists_right random
        apply Entails.sepExists_right nullVal
        apply Entails.sepExists_right bs
        exact Entails.pure_right h (Entails.refl _)
    apply Entails.sepExists_right pre
    apply Entails.sepExists_right suf
    apply Entails.sepExists_right random
    apply Entails.sepExists_right nullVal
    apply Entails.sepExists_right secret
    apply Entails.sepExists_right G
    apply Entails.pure_right ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, hrestore⟩
    rw [hbytes]
    exact Entails.of_eq (by ac_rfl)
  | some snap =>
    rcases snap with ⟨pre, random, suf, nullVal, secret⟩
    conv => lhs; unfold MallocngAuxvState; dsimp only
    let G := ghostMapAuth (auxvGhost γ)
      (MallocngAuxvAuthMap auxv (some (pre, random, suf, nullVal, secret)))
    conv => lhs; rw [← sepConj_assoc, sepConj_comm G, sepConj_assoc]
    apply Entails.pure_left
    intro hw
    have hrestore :
        (auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦₆₄ secret) ∗ G ⊢
          MallocngAuxvState γ auxv (some (pre, random, suf, nullVal, secret)) := by
      conv =>
        rhs
        unfold MallocngAuxvState
        dsimp only
        rw [← sepConj_assoc, sepConj_comm G, sepConj_assoc]
      exact Entails.pure_right hw (Entails.of_eq (by ac_rfl))
    apply Entails.sepExists_right pre
    apply Entails.sepExists_right suf
    apply Entails.sepExists_right random
    apply Entails.sepExists_right nullVal
    apply Entails.sepExists_right secret
    apply Entails.sepExists_right G
    exact Entails.pure_right ⟨hw, hrestore⟩ (Entails.of_eq (by ac_rfl))

end CaseStudies.AlloyRlp.Proofs
