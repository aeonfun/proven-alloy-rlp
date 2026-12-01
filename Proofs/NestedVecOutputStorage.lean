module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Transfer the actual complete grown byte allocation to the reviewed owned
child, retaining its spare bytes, exact push capacity and dangling sentinel. -/
theorem nestedChild_storage_reviewed (h : HeapContext) (values : List UInt8) (a : TierCAllocation)
    (hc : a.capacity = tierCVecCapacity 8 0 values.length) (hb : a.capacity < 2^63)
    (hz : a.capacity = 0 → a.data = 1#64) :
    nestedChildGrowOld h.iface h.γ a.data a.capacity (values.map UInt8.toBitVec) ⊢
      tierCOwnedVec h a.data 1 1 values.length a.capacity values ∗
        ⌜TierCFreshVecShape a.data 1 values.length a.capacity ∧
          a.capacity = tierCVecCapacity 8 0 values.length⌝ := by
  have hbounds := tierCVecCapacity_fresh_bounds 8 (by decide) values.length
  have hr : values.length ≤ a.capacity := by omega
  have hshape : TierCFreshVecShape a.data 1 values.length a.capacity := by
    refine ⟨?_, hz⟩
    intro hv
    simpa only [hv, tierCVecCapacity] using hc
  unfold nestedChildGrowOld
  split
  · rename_i he
    have hdata := hz he
    have hp : values.length = 1 * values.length ∧ values.length ≤ a.capacity ∧
        a.data ≠ 0#64 ∧ a.data.toNat % 1 = 0 ∧ 1 * a.capacity < 2^63 ∧
        a.data.toNat + 1 * a.capacity ≤ 2^64 := by
      rw [hdata, he]
      exact ⟨by simp, (by simpa only [he] using hr), by decide, by decide, by decide, by decide⟩
    apply Entails.trans (Entails.pure_right hp (Entails.refl _))
    apply Entails.trans (Entails.pure_right (And.intro hshape hc) (Entails.refl _))
    simp only [tierCOwnedVec, tierCVecStorage, he, ↓reduceIte] at *
    sep_entail
  · rename_i he
    apply Entails.pure_left
    intro hwf
    have hp : values.length = 1 * values.length ∧ values.length ≤ a.capacity ∧
        a.data ≠ 0#64 ∧ a.data.toNat % 1 = 0 ∧ 1 * a.capacity < 2^63 ∧
        a.data.toNat + 1 * a.capacity ≤ 2^64 := by
      exact ⟨by simp, hr, hwf.1, Nat.mod_one _, by simpa using hb, by simpa using Nat.le_of_lt hwf.2.2.1⟩
    apply Entails.trans (Entails.pure_right hp (Entails.refl _))
    apply Entails.trans (Entails.pure_right (And.intro hshape hc) (Entails.refl _))
    simp only [tierCOwnedVec, tierCVecStorage, he, ↓reduceIte, Nat.one_mul, MallocngInitBlock,
      List.length_map]
    sep_entail

/-- Every decoded child token/spare region transfers exactly once. -/
theorem nestedDecodedTokens_reviewed (h : HeapContext)
    (children : List (List UInt8 × TierCAllocation))
    (hc : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length ∧
      child.2.capacity < 2^63 ∧ (child.2.capacity = 0 → child.2.data = 1#64)) :
    nestedDecodedTokens h.iface h.γ children ⊢
      Obj.sepAll (children.map fun (v, a) =>
        tierCOwnedVec h a.data 1 1 v.length a.capacity v ∗
        ⌜TierCFreshVecShape a.data 1 v.length a.capacity ∧
          a.capacity = tierCVecCapacity 8 0 v.length⌝) := by
  induction children with
  | nil => exact Entails.refl _
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    have hhead := hc (values, a) (by simp)
    have htail := ih (fun child hm => hc child (List.mem_cons_of_mem _ hm))
    simp only [nestedDecodedTokens, List.map_cons, sepAll_cons] at htail ⊢
    exact sepConj_mono (nestedChild_storage_reviewed h values a hhead.1 hhead.2.1 hhead.2.2) htail

theorem tierCNestedRecords_length (values : List (List UInt8)) (allocs : List TierCAllocation)
    (ha : allocs.length = values.length) :
    (tierCNestedRecords values allocs).length = 24 * values.length := by
  induction values generalizing allocs with
  | nil => have he : allocs = [] := List.length_eq_zero_iff.mp ha; subst allocs; rfl
  | cons value rest ih =>
    cases allocs with
    | nil => simp at ha
    | cons a allocs =>
      have ht := ih allocs (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using ha)
      simp only [tierCNestedRecords, List.zip_cons_cons, List.map_cons, List.flatten_cons,
        List.length_append, wordLE_length, List.length_cons] at ht ⊢
      omega

/-- The actual grown outer allocation becomes the reviewed owned C descriptor
array, with exactly the same allocation token and all spare descriptor bytes. -/
theorem nestedVec_outer_storage_reviewed (h : HeapContext) (values : List (List UInt8))
    (allocs : List TierCAllocation) (data : BitVec 64) (capacity : Nat)
    (ha : allocs.length = values.length) (hr : values.length ≤ capacity)
    (hc : capacity ≠ 0) (hb : 24 * capacity < 2^63) :
    pointsToBytes data ((tierCNestedRecords values allocs).map UInt8.toBitVec) ∗
      nestedDecodedOuter h.iface h.γ data capacity values.length ⊢
      tierCOwnedVec h data 24 8 values.length capacity (tierCNestedRecords values allocs) := by
  have hl := tierCNestedRecords_length values allocs ha
  simp only [nestedDecodedOuter, hc, ↓reduceIte]
  apply Entails.trans (by rw [sepConj_comm]; exact Entails.refl _)
  rw [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨hdata, halign, hwrap⟩
  have hp : (tierCNestedRecords values allocs).length = 24 * values.length ∧
      values.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      24 * capacity < 2^63 ∧ data.toNat + 24 * capacity ≤ 2^64 :=
    ⟨hl, hr, hdata, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) halign), hb,
      Nat.le_of_lt hwrap⟩
  apply Entails.trans (Entails.pure_right hp (Entails.refl _))
  simp only [tierCOwnedVec, tierCVecStorage, hc, ↓reduceIte, hl]
  have hs : 24 * capacity - 24 * values.length = 24 * (capacity - values.length) := by omega
  rw [hs]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
