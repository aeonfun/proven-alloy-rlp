module

public import CaseStudies.AlloyRlp.Proofs.Model
public import CaseStudies.AlloyRlp.Spec.Contracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem minimalBE_length (n : Nat) :
    (minimalBE n).length = if n = 0 then 0 else n.log2 / 8 + 1 := by
  by_cases hz : n = 0 <;> simp [minimalBE, hz]

theorem clz_bytes (n : BitVec 64) (hn : n.toNat ≠ 0) :
    n.clz >>> 3 = BitVec.ofNat 64 (7 - n.toNat.log2 / 8) := by
  have hl : n.toNat.log2 < 64 := (Nat.log2_lt hn).2 n.isLt
  rw [clz_eq_log2_64 n hn]
  have hdiv : (63 - n.toNat.log2) / 8 = 7 - n.toNat.log2 / 8 := by omega
  bv_arith

theorem headerLength_short (list : Bool) (n : Nat) (hn : n < 56) :
    headerLength ⟨list, n⟩ = 1 := by
  simp [headerLength, encodeHeader, hn]

theorem headerLength_long (list : Bool) (n : Nat) (hn : 56 ≤ n) :
    headerLength ⟨list, n⟩ = n.log2 / 8 + 2 := by
  have hz : n ≠ 0 := by omega
  simp [headerLength, encodeHeader, show ¬n < 56 by omega, minimalBE_length, hz]

theorem headerLength_clz (list : Bool) (n : BitVec 64) (hn : 56 ≤ n.toNat) :
    9#64 - (n.clz >>> 3) = BitVec.ofNat 64 (headerLength ⟨list, n.toNat⟩) := by
  have hz : n.toNat ≠ 0 := by omega
  have hl : n.toNat.log2 < 64 := (Nat.log2_lt hz).2 n.isLt
  rw [clz_bytes n hz, headerLength_long list n.toNat hn]
  bv_arith

theorem headerLength_bounds (list : Bool) (n : BitVec 64) :
    1 ≤ headerLength ⟨list, n.toNat⟩ ∧ headerLength ⟨list, n.toNat⟩ ≤ 9 := by
  by_cases hs : n.toNat < 56
  · rw [headerLength_short list n.toNat hs]; omega
  · rw [headerLength_long list n.toNat (by omega)]
    have hz : n.toNat ≠ 0 := by omega
    have hl : n.toNat.log2 < 64 := (Nat.log2_lt hz).2 n.isLt
    omega

theorem encode_byte_ofNat (n : Nat) : (UInt8.ofNat n).toBitVec = BitVec.ofNat 8 n := rfl

theorem header_string_byte (n : BitVec 64) (hn : n.toNat < 56) :
    BitVec.zeroExtend 8 (4294967168#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 n)) =
      (UInt8.ofNat (128 + n.toNat)).toBitVec := by
  rw [encode_byte_ofNat]
  bv_bits

theorem header_list_byte (n : BitVec 64) (hn : n.toNat < 56) :
    BitVec.zeroExtend 8 (4294967232#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 n)) =
      (UInt8.ofNat (192 + n.toNat)).toBitVec := by
  rw [encode_byte_ofNat]
  bv_bits

theorem unpack_rev64 (n : BitVec 64) :
    unpack64 (rev64 n) =
      [n.extractLsb' 56 8, n.extractLsb' 48 8, n.extractLsb' 40 8, n.extractLsb' 32 8,
       n.extractLsb' 24 8, n.extractLsb' 16 8, n.extractLsb' 8 8, n.extractLsb' 0 8] := by
  simp only [unpack64, rev64, List.cons.injEq, and_true]
  repeat' constructor
  all_goals bv_slice

theorem minimalBE_bytes (n : BitVec 64) (hn : n.toNat ≠ 0) :
    (minimalBE n.toNat).map UInt8.toBitVec =
      (unpack64 (rev64 n)).drop (7 - n.toNat.log2 / 8) := by
  have hl : n.toNat.log2 < 64 := (Nat.log2_lt hn).2 n.isLt
  have hk : n.toNat.log2 / 8 = 0 ∨ n.toNat.log2 / 8 = 1 ∨
      n.toNat.log2 / 8 = 2 ∨ n.toNat.log2 / 8 = 3 ∨ n.toNat.log2 / 8 = 4 ∨
      n.toNat.log2 / 8 = 5 ∨ n.toNat.log2 / 8 = 6 ∨ n.toNat.log2 / 8 = 7 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk
  all_goals
    simp [minimalBE, hn, hk, List.range_succ, encode_byte_ofNat, unpack_rev64]
    repeat' constructor
    all_goals bv_arith

theorem encodeHeader_long_bytes (list : Bool) (n : BitVec 64) (hn : 56 ≤ n.toNat) :
    (encodeHeader ⟨list, n.toNat⟩).map UInt8.toBitVec =
      BitVec.ofNat 8 ((if list then 247 else 183) + (n.toNat.log2 / 8 + 1)) ::
        (unpack64 (rev64 n)).drop (7 - n.toNat.log2 / 8) := by
  have hz : n.toNat ≠ 0 := by omega
  simp only [encodeHeader, show ¬n.toNat < 56 by omega, ↓reduceIte,
    List.map_cons, encode_byte_ofNat, minimalBE_length, hz, ↓reduceIte, minimalBE_bytes n hz]
  cases list <;> rfl

end CaseStudies.AlloyRlp.Proofs
