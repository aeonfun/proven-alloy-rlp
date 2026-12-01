module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnership
public import VerifiedLibraries.Mallocng.Proofs.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Existing nonzero vector storage already carries the concrete allocator's
stronger alignment and strict address bound. These facts are proved from the
owned block token, rather than imposed on the reviewed eight-aligned vector. -/
theorem append_owned_to_init (h : HeapContext) (data : BitVec 64) (capacity length : Nat)
    (payload : List UInt8) (hc : capacity ≠ 0) :
    tierCOwnedVec {h with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      data 8 8 length capacity payload ⊢
    ⌜(MallocngInitBlock VerifiedLibraries.Mallocng.Proofs.mallocngIface h.γ).pureWf
      data (8 * capacity, payload.map UInt8.toBitVec)⌝ ∗
    (MallocngInitBlock VerifiedLibraries.Mallocng.Proofs.mallocngIface h.γ).interp
      data (8 * capacity, payload.map UInt8.toBitVec) := by
  unfold tierCOwnedVec tierCVecStorage
  simp only [hc, ↓reduceIte]
  apply Entails.pure_left
  intro hshape
  change MallocngBlockToken h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 payload.length) (8 * capacity - payload.length) ⊢ _
  refine Entails.trans (sepConj_mono_left (mallocngBlock_wf h.γ data (8 * capacity))) ?_
  rw [sepConj_assoc]
  apply Entails.pure_left
  intro hwf
  apply Entails.pure_right
  · refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
    · have hb := hwf.2.2.1
      omega
    · simp only [List.length_map]
      omega
  · simp only [MallocngInitBlock, List.length_map, VerifiedLibraries.Mallocng.Proofs.mallocngIface]
    exact Entails.refl _

/-- Successful allocator ownership reconstructs all reviewed vector clauses.
The allocator's sixteen-byte alignment proves the required eight-byte alignment. -/
theorem append_init_to_owned (h : HeapContext) (data : BitVec 64) (capacity length : Nat)
    (payload : List UInt8) (hc : 0 < capacity) (hlen : payload.length = 8 * length)
    (hroom : length ≤ capacity) (hsize : 8 * capacity < 2^63)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, payload.map UInt8.toBitVec)) :
    (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, payload.map UInt8.toBitVec) ⊢
      tierCOwnedVec h data 8 8 length capacity payload := by
  unfold tierCOwnedVec
  apply Entails.pure_right
  · refine ⟨hlen, hroom, hwf.1, ?_, hsize, by have hb := hwf.2.2.1; omega⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) hwf.2.1)
  · unfold tierCVecStorage
    simp only [show capacity ≠ 0 by omega, ↓reduceIte, MallocngInitBlock, List.length_map]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
