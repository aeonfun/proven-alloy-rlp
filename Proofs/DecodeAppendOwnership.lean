module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The owned vector has exactly the next eight writable bytes and retains
all later spare capacity. No initialized value or allocation token is dropped. -/
theorem append_storage_split_slot (h : HeapContext) (data : BitVec 64)
    (capacity length : Nat) (payload : List UInt8)
    (hp : payload.length = 8 * length) (hr : length < capacity)
    (hcap : 8 * capacity ≤ 2^64) :
    tierCVecStorage h data 8 capacity payload =
      h.iface.Block h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 (8 * length)) 8 ∗
      memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1))) := by
  have hc : capacity ≠ 0 := by omega
  unfold tierCVecStorage
  simp only [hc, ↓reduceIte, hp]
  rw [show 8 * capacity - 8 * length = 8 + 8 * (capacity - (length + 1)) by omega]
  rw [memRegion_split _ 8 (8 * (capacity - (length + 1))) (by omega)]
  have ha : data + BitVec.ofNat 64 (8 * length) + 8#64 =
      data + BitVec.ofNat 64 (8 * (length + 1)) := by bv_arith
  rw [ha]

/-- Reassemble the initialized prefix and newly stored word into the exact
post-push vector storage, preserving its allocation token and spare bytes. -/
theorem append_storage_after_store (h : HeapContext) (data : BitVec 64)
    (capacity length value : Nat) (payload : List UInt8)
    (hp : payload.length = 8 * length) (hr : length < capacity) :
    h.iface.Block h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value) ∗
      memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1))) =
    tierCVecStorage h data 8 capacity (payload ++ wordLE value) := by
  have hc : capacity ≠ 0 := by omega
  unfold tierCVecStorage
  simp only [hc, ↓reduceIte, List.map_append, pointsToBytes_append, List.length_map,
    List.length_append, wordLE_length, hp, wordLE_bytes, ← pointsTo64_eq_pointsToBytes]
  have ha : data + BitVec.ofNat 64 (8 * length + 8) =
      data + BitVec.ofNat 64 (8 * (length + 1)) := by bv_arith
  have hs : 8 * capacity - (8 * length + 8) = 8 * (capacity - (length + 1)) := by omega
  rw [ha, hs]
  ac_rfl

/-- The initialized-length and address/alignment clauses of the reviewed
owned vector remain valid after one successful store into spare capacity. -/
theorem append_owned_after_store (h : HeapContext) (data : BitVec 64)
    (capacity length value : Nat) (payload : List UInt8)
    (hshape : payload.length = 8 * length ∧ length ≤ capacity ∧
      data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64)
    (hr : length < capacity) :
    h.iface.Block h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value) ∗
      memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1))) ⊢
    tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) := by
  rw [append_storage_after_store h data capacity length value payload hshape.1 hr]
  unfold tierCOwnedVec
  apply Entails.pure_right
  · refine ⟨?_, by omega, hshape.2.2⟩
    simp only [List.length_append, wordLE_length, hshape.1]
    omega
  · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
