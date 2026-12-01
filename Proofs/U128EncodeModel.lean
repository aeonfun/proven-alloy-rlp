module

public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem u128Value_bound (lo hi : BitVec 64) : u128Value lo hi < 2^128 := by
  have hl := lo.isLt
  have hh := hi.isLt
  unfold u128Value
  omega

theorem u128Value_log2 (lo hi : BitVec 64) (hh : hi.toNat ≠ 0) :
    (u128Value lo hi).log2 = hi.toNat.log2 + 64 := by
  have hl := lo.isLt
  have hlow := Nat.log2_self_le hh
  have hupp := Nat.lt_log2_self (n := hi.toNat)
  have hn : u128Value lo hi ≠ 0 := by unfold u128Value; omega
  apply (Nat.log2_eq_iff hn).mpr
  constructor
  · rw [Nat.pow_add]
    unfold u128Value
    omega
  · rw [show hi.toNat.log2 + 64 + 1 = (hi.toNat.log2 + 1) + 64 by omega, Nat.pow_add]
    unfold u128Value
    omega

theorem u128_clz_bytes (lo hi : BitVec 64) (hn : u128Value lo hi ≠ 0) :
    (if (hi == 0#64) = true then lo.clz + 64#64 else hi.clz) >>> 3 =
      BitVec.ofNat 64 (15 - (u128Value lo hi).log2 / 8) := by
  by_cases hh : hi = 0#64
  · have hz : lo.toNat ≠ 0 := by simpa [u128Value, hh] using hn
    have hl : lo.toNat.log2 < 64 := (Nat.log2_lt hz).2 lo.isLt
    simp only [hh, beq_self_eq_true, ↓reduceIte, u128Value, BitVec.toNat_zero,
      Nat.mul_zero, Nat.add_zero]
    rw [clz_eq_log2_64 lo hz]
    have hd : (63 - lo.toNat.log2 + 64) / 8 = 15 - lo.toNat.log2 / 8 := by omega
    bv_arith
  · have hz : hi.toNat ≠ 0 := by bv_arith
    simp only [beq_iff_eq, hh, ↓reduceIte]
    rw [clz_bytes hi hz, u128Value_log2 lo hi hz]
    have hl : hi.toNat.log2 < 64 := (Nat.log2_lt hz).2 hi.isLt
    have hd : 15 - (hi.toNat.log2 + 64) / 8 = 7 - hi.toNat.log2 / 8 := by omega
    rw [hd]

theorem encodeU128_long (lo hi : BitVec 64) (hn : 128 ≤ u128Value lo hi) :
    encodeU128 (u128Value lo hi) =
      UInt8.ofNat (128 + ((u128Value lo hi).log2 / 8 + 1)) :: minimalBE (u128Value lo hi) := by
  let n := u128Value lo hi
  have hz : n ≠ 0 := by dsimp [n]; omega
  have hl : n.log2 < 128 := (Nat.log2_lt hz).2 (u128Value_bound lo hi)
  have hw := minimalBE_length n
  simp only [hz, ↓reduceIte] at hw
  change encodeUInt n = UInt8.ofNat (128 + (n.log2 / 8 + 1)) :: minimalBE n
  by_cases hs : n < 256
  · have hlog : n.log2 < 8 := (Nat.log2_lt hz).2 hs
    have hdiv : n.log2 / 8 = 0 := by omega
    simp [encodeUInt, minimalBE_single n hz hs, encodeBytes,
      Nat.mod_eq_of_lt hs, show ¬ n < 128 by dsimp [n]; omega, hdiv]
  · have hlo : 8 ≤ n.log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have hne : (minimalBE n).length ≠ 1 := by omega
    have hsmall : n.log2 / 8 + 1 < 56 := by omega
    simp [encodeUInt, encodeBytes_not_single _ hne, encodeHeader, hsmall, hw]

theorem u128Length_long (lo hi : BitVec 64) (hn : 128 ≤ u128Value lo hi) :
    u128Length (u128Value lo hi) = (u128Value lo hi).log2 / 8 + 2 := by
  have hz : u128Value lo hi ≠ 0 := by omega
  simp [u128Length, encodeU128_long lo hi hn, minimalBE_length, hz]

theorem minimalBE_u128_bytes (lo hi : BitVec 64) (hn : u128Value lo hi ≠ 0) :
    (minimalBE (u128Value lo hi)).map UInt8.toBitVec =
      (unpack64 (rev64 hi) ++ unpack64 (rev64 lo)).drop
        (15 - (u128Value lo hi).log2 / 8) := by
  have hl : (u128Value lo hi).log2 < 128 := (Nat.log2_lt hn).2 (u128Value_bound lo hi)
  have hk : (u128Value lo hi).log2 / 8 = 0 ∨ (u128Value lo hi).log2 / 8 = 1 ∨
      (u128Value lo hi).log2 / 8 = 2 ∨ (u128Value lo hi).log2 / 8 = 3 ∨
      (u128Value lo hi).log2 / 8 = 4 ∨ (u128Value lo hi).log2 / 8 = 5 ∨
      (u128Value lo hi).log2 / 8 = 6 ∨ (u128Value lo hi).log2 / 8 = 7 ∨
      (u128Value lo hi).log2 / 8 = 8 ∨ (u128Value lo hi).log2 / 8 = 9 ∨
      (u128Value lo hi).log2 / 8 = 10 ∨ (u128Value lo hi).log2 / 8 = 11 ∨
      (u128Value lo hi).log2 / 8 = 12 ∨ (u128Value lo hi).log2 / 8 = 13 ∨
      (u128Value lo hi).log2 / 8 = 14 ∨ (u128Value lo hi).log2 / 8 = 15 := by omega
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
  all_goals
    simp [minimalBE, hn, hk, List.range_succ, encode_byte_ofNat, unpack_rev64]
    repeat' constructor
    all_goals
      simp only [u128Value]
      bv_arith

theorem encodeU128_long_bytes (lo hi : BitVec 64) (hn : 128 ≤ u128Value lo hi) :
    (encodeU128 (u128Value lo hi)).map UInt8.toBitVec =
      BitVec.ofNat 8 (128 + ((u128Value lo hi).log2 / 8 + 1)) ::
        (unpack64 (rev64 hi) ++ unpack64 (rev64 lo)).drop
          (15 - (u128Value lo hi).log2 / 8) := by
  rw [encodeU128_long lo hi hn, List.map_cons, encode_byte_ofNat,
    minimalBE_u128_bytes lo hi (by omega)]

theorem u128_encode_prefix (k : Nat) (hk : k ≤ 15) :
    128#8 ||| BitVec.zeroExtend 8 (16#64 - BitVec.ofNat 64 k) =
      128#8 + BitVec.ofNat 8 (16 - k) := by
  bv_bits

@[simp, arm64_norm, wp_norm] theorem u128_compare_128 (lo hi : BitVec 64) :
    ConditionHolds .CS
      (AddWithCarry64 hi 18446744073709551615#64 ((128#64).ule lo)).2 =
      decide (128 ≤ u128Value lo hi) := by
  have hf : ConditionHolds .CS
      (AddWithCarry64 hi 18446744073709551615#64 ((128#64).ule lo)).2 =
        ((hi != 0#64) || (128#64).ule lo) := by
    have hcarry (c : Bool) : ConditionHolds .CS
        (AddWithCarry64 hi 18446744073709551615#64 c).2 = ((hi != 0#64) || c) := by
      cases c <;> dsimp only [ConditionHolds, AddWithCarry64] <;> bv_robdd
    exact hcarry _
  rw [hf]
  by_cases hh : hi = 0#64
  · subst hi
    simp only [bne_self_eq_false, Bool.false_or, u128Value, BitVec.toNat_zero,
      Nat.mul_zero, Nat.add_zero]
    rfl
  · have hlarge : 128 ≤ u128Value lo hi := by unfold u128Value; bv_arith
    simp [hh, hlarge]

theorem u128_clz_bytes_selected (lo hi : BitVec 64) (hn : u128Value lo hi ≠ 0) :
    (if (hi != 0#64) = true then hi.clz else lo.clz + 64#64) >>> 3 =
      BitVec.ofNat 64 (15 - (u128Value lo hi).log2 / 8) := by
  have h := u128_clz_bytes lo hi hn
  by_cases hh : hi = 0#64 <;> simpa [hh] using h

@[simp, arm64_norm, wp_norm] theorem u128Value_zero_hi (lo : BitVec 64) :
    u128Value lo 0#64 = lo.toNat := by simp [u128Value]

theorem u128_prefix_extract (w : BitVec 64) :
    BitVec.zeroExtend 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w) ||| 549755814016#64) =
      128#8 ||| BitVec.zeroExtend 8 w := by
  bv_slice

end CaseStudies.AlloyRlp.Proofs
