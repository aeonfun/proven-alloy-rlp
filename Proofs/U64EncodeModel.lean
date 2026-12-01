module

public import CaseStudies.AlloyRlp.Proofs.EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem minimalBE_single (n : Nat) (hn : n ≠ 0) (hsmall : n < 256) :
    minimalBE n = [UInt8.ofNat n] := by
  have hl : n.log2 < 8 := (Nat.log2_lt hn).2 hsmall
  have hw : n.log2 / 8 = 0 := by omega
  simp [minimalBE, hn, hw, List.range_succ, Nat.mod_eq_of_lt hsmall]

theorem encodeU64_short (n : Nat) (hn : n < 128) :
    encodeU64 n = if n = 0 then [128] else [UInt8.ofNat n] := by
  by_cases hz : n = 0
  · subst n; simp [encodeU64, encodeUInt, minimalBE, encodeBytes, encodeHeader]
  · have hb : n < 256 := by omega
    simp [encodeU64, encodeUInt, minimalBE_single n hz hb, encodeBytes, hz,
      Nat.mod_eq_of_lt hb, hn]

theorem encodeBytes_not_single (bytes : List UInt8) (hn : bytes.length ≠ 1) :
    encodeBytes bytes = encodeHeader ⟨false, bytes.length⟩ ++ bytes := by
  cases bytes with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => simp at hn
    | cons b tail => rfl

theorem encodeU64_long (n : BitVec 64) (hn : 128 ≤ n.toNat) :
    encodeU64 n.toNat =
      UInt8.ofNat (128 + (n.toNat.log2 / 8 + 1)) :: minimalBE n.toNat := by
  have hz : n.toNat ≠ 0 := by omega
  have hl : n.toNat.log2 < 64 := (Nat.log2_lt hz).2 n.isLt
  have hw := minimalBE_length n.toNat
  simp only [hz, ↓reduceIte] at hw
  by_cases hs : n.toNat < 256
  · have hlog : n.toNat.log2 < 8 := (Nat.log2_lt hz).2 hs
    have hdiv : n.toNat.log2 / 8 = 0 := by omega
    simp [encodeU64, encodeUInt, minimalBE_single n.toNat hz hs,
      encodeBytes, Nat.mod_eq_of_lt hs, show ¬ n.toNat < 128 by omega, hdiv]
  · have hlo : 8 ≤ n.toNat.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have hne : (minimalBE n.toNat).length ≠ 1 := by omega
    have hsmall : n.toNat.log2 / 8 + 1 < 56 := by omega
    simp [encodeU64, encodeUInt, encodeBytes_not_single _ hne, encodeHeader,
      hsmall, hw]

theorem u64Length_short (n : Nat) (hn : n < 128) : u64Length n = 1 := by
  unfold u64Length
  rw [encodeU64_short n hn]
  split <;> rfl

theorem u64Length_long (n : BitVec 64) (hn : 128 ≤ n.toNat) :
    u64Length n.toNat = n.toNat.log2 / 8 + 2 := by
  have hz : n.toNat ≠ 0 := by omega
  simp [u64Length, encodeU64_long n hn, minimalBE_length, hz]

theorem encodeU64_long_bytes (n : BitVec 64) (hn : 128 ≤ n.toNat) :
    (encodeU64 n.toNat).map UInt8.toBitVec =
      BitVec.ofNat 8 (128 + (n.toNat.log2 / 8 + 1)) ::
        (unpack64 (rev64 n)).drop (7 - n.toNat.log2 / 8) := by
  have hz : n.toNat ≠ 0 := by omega
  rw [encodeU64_long n hn, List.map_cons, encode_byte_ofNat, minimalBE_bytes n hz]

theorem u64_encode_prefix (k : Nat) (hk : k ≤ 7) :
    128#8 ||| BitVec.zeroExtend 8 (8#64 - BitVec.ofNat 64 k) =
      128#8 + BitVec.ofNat 8 (8 - k) := by
  bv_bits

end CaseStudies.AlloyRlp.Proofs
