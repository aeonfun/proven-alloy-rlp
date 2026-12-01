module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem appendRecord_length (data capacity : Nat) (r : AppendResult) :
    (appendRecord data capacity r).length = 40 := by
  simp only [appendRecord, List.length_append, wordLE_length]

theorem append_record (p data : BitVec 64) (capacity : Nat) (r : AppendResult) :
    pointsToBytes p ((appendRecord data.toNat capacity r).map UInt8.toBitVec) =
      (p ↦₆₄ data) ∗ ((p + 8#64) ↦₆₄ BitVec.ofNat 64 r.values.length) ∗
      ((p + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((p + 24#64) ↦₆₄ BitVec.ofNat 64 r.consumed) ∗
      ((p + 32#64) ↦₆₄ BitVec.ofNat 64 r.error) := by
  simp only [appendRecord, List.map_append, pointsToBytes_append, List.length_append,
    wordLE_bytes, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    unpack64_length, ← pointsTo64_eq_pointsToBytes]
  ac_rfl

theorem tierCVecCapacity_of_le (minimum capacity length : Nat) (h : length ≤ capacity) :
    tierCVecCapacity minimum capacity length = capacity := by
  induction length with
  | zero => rfl
  | succ length ih =>
    rw [tierCVecCapacity, ih (by omega), ite_eq_left (by omega)]

theorem tierCVecCapacity_mono_length (minimum capacity length : Nat) :
    tierCVecCapacity minimum capacity length ≤ tierCVecCapacity minimum capacity (length + 1) := by
  rw [tierCVecCapacity]
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem tierCVecCapacity_ge_initial (minimum capacity length : Nat) :
    capacity ≤ tierCVecCapacity minimum capacity length := by
  induction length with
  | zero => exact Nat.le_refl _
  | succ length ih => exact Nat.le_trans ih (tierCVecCapacity_mono_length minimum capacity length)

theorem tierCVecCapacity_room (minimum capacity length : Nat) (hm : 0 < minimum) :
    length ≤ tierCVecCapacity minimum capacity length := by
  induction length with
  | zero => exact Nat.zero_le _
  | succ length ih =>
    rw [tierCVecCapacity]
    split
    · omega
    · have hb := Nat.le_max_right minimum (2 * tierCVecCapacity minimum capacity length)
      have hm' := Nat.le_max_left minimum (2 * tierCVecCapacity minimum capacity length)
      omega

/-- Bound repeated doubling by the final initialized length, with the entire
entry reservation retained when it is larger. -/
theorem tierCVecCapacity_bound (minimum capacity length : Nat) :
    tierCVecCapacity minimum capacity length ≤ max capacity (2 * length + minimum) := by
  induction length with
  | zero => exact Nat.le_max_left _ _
  | succ length ih =>
    rw [tierCVecCapacity]
    split
    · exact Nat.le_trans ih (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩)
    · have hbound : max minimum (2 * tierCVecCapacity minimum capacity length) ≤
          2 * (length + 1) + minimum := Nat.max_le.mpr ⟨by omega, by omega⟩
      exact Nat.le_trans hbound (Nat.le_max_right _ _)

/-- The request ceiling in the reviewed append domain covers every repeated
push, including calls that start with a reserved or nonempty allocation. -/
theorem append_capacity_request_bound (capacity wireLength length : Nat)
    (hlen : length ≤ capacity + wireLength) :
    8 * tierCVecCapacity 4 capacity length ≤ tierCMaxRequest (wireLength + 8 * capacity) := by
  have hb := tierCVecCapacity_bound 4 capacity length
  have hm : max capacity (2 * length + 4) ≤ 2 * (capacity + wireLength) + 4 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  unfold tierCMaxRequest
  omega

theorem decodeAppendU64_header_error (old : List Nat) (bytes : List UInt8)
    (e : DecodeError) (he : decodeBytesList bytes = .error e) :
    decodeAppendU64 old bytes = ⟨old, 0, e.code⟩ := by
  simp only [decodeAppendU64, he]

theorem decodeAppendU64_empty (old : List Nat) :
    decodeAppendU64 old [] = ⟨old, 0, 1⟩ := by
  rfl

theorem decodeAppendU64_empty_list (old : List Nat) (suffix : List UInt8) :
    decodeAppendU64 old (192 :: suffix) = ⟨old, 1, 0⟩ := by
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, explicitHeader,
    Except.mapError, Except.bind, Bind.bind, appendUIntItems]

theorem decodeAppendU64_literal (old : List Nat) (first : UInt8) (tail : List UInt8)
    (hp : first.toNat < 128) :
    decodeAppendU64 old (first :: tail) = ⟨old, 0, 8⟩ := by
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hp,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code]

end CaseStudies.AlloyRlp.Proofs
