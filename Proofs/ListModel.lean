module

public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

def u64PayloadLength (values : List (BitVec 64)) : Nat :=
  (values.map fun v => u64Length v.toNat).sum

@[simp] theorem u64PayloadLength_nil : u64PayloadLength [] = 0 := rfl
@[simp] theorem u64PayloadLength_cons (v : BitVec 64) (vs : List (BitVec 64)) :
    u64PayloadLength (v :: vs) = u64Length v.toNat + u64PayloadLength vs := rfl

theorem u64Length_bounds (v : BitVec 64) : 1 ≤ u64Length v.toNat ∧ u64Length v.toNat ≤ 9 := by
  by_cases hs : v.toNat < 128
  · rw [u64Length_short _ hs]; omega
  · rw [u64Length_long v (by omega)]
    have hl : v.toNat.log2 < 64 := (Nat.log2_lt (by omega)).2 v.isLt
    omega

theorem u64PayloadLength_bound (vs : List (BitVec 64)) :
    u64PayloadLength vs ≤ 9 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have hb := u64Length_bounds v
    simp only [u64PayloadLength_cons, List.length_cons]
    omega

@[simp] theorem u64Slice_length (vs : List (BitVec 64)) :
    (u64Slice vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (wordLE v.toNat ++ u64Slice vs).length = _
    rw [List.length_append, wordLE_length, ih, List.length_cons]
    omega

theorem u64Slice_cons_bytes (v : BitVec 64) (vs : List (BitVec 64)) :
    (u64Slice (v :: vs)).map UInt8.toBitVec =
      unpack64 v ++ (u64Slice vs).map UInt8.toBitVec := by
  change (wordLE v.toNat ++ u64Slice vs).map UInt8.toBitVec = _
  rw [List.map_append, wordLE_bytes]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem u64Slice_cons_ro (p : BitVec 64) (v : BitVec 64) (vs : List (BitVec 64)) :
    pointsToBytesRO p ((u64Slice (v :: vs)).map UInt8.toBitVec) =
      pointsTo64RO p v ∗ pointsToBytesRO (p + 8#64) ((u64Slice vs).map UInt8.toBitVec) := by
  rw [u64Slice_cons_bytes, pointsToBytesRO_append, unpack64_length,
    ← pointsTo64RO_eq_pointsToBytesRO]

theorem listLengthU64_model (vs : List (BitVec 64)) :
    listLengthU64 (vs.map BitVec.toNat) =
      headerLength ⟨true, u64PayloadLength vs⟩ + u64PayloadLength vs := by
  have hl : ((vs.map BitVec.toNat).map encodeU64).flatten.length = u64PayloadLength vs := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
        u64PayloadLength_cons, u64Length]
  simp only [listLengthU64, encodeListU64, List.length_append, hl, headerLength]

@[simp, arm64_norm, wp_norm] theorem u64Length_machine (v : BitVec 64) :
    (if (128#64).ule v = true then 9#64 - (v.clz >>> 3) else 1#64) =
      BitVec.ofNat 64 (u64Length v.toNat) := by
  by_cases hs : v.toNat < 128
  · have hc : (128#64).ule v = false := by bv_arith
    rw [hc, u64Length_short _ hs]
    rfl
  · have hc : (128#64).ule v = true := by bv_arith
    have hz : v.toNat ≠ 0 := by omega
    have hl : v.toNat.log2 < 64 := (Nat.log2_lt hz).2 v.isLt
    rw [hc, u64Length_long v (by omega)]
    simp only [↓reduceIte, clz_bytes v hz]
    bv_arith

@[simp, arm64_norm, wp_norm] theorem listHeaderLength_machine (v : BitVec 64) :
    (if (56#64).ule v = true then 9#64 - (v.clz >>> 3) else 1#64) =
      BitVec.ofNat 64 (headerLength ⟨true, v.toNat⟩) := by
  by_cases hs : v.toNat < 56
  · have hc : (56#64).ule v = false := by bv_arith
    rw [hc, headerLength_short true _ hs]
    rfl
  · have hc : (56#64).ule v = true := by bv_arith
    rw [hc]
    simp only [↓reduceIte, headerLength_clz true v (by omega)]

end CaseStudies.AlloyRlp.Proofs
