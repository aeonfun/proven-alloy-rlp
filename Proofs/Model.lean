module

public import CaseStudies.AlloyRlp.Proofs.Code
public import ProofLib.BV.Bits
public import ProofLib.BV.ReflectROBDD

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem fold_bigEndian_bound (xs : List UInt8) (acc k : Nat)
    (ha : acc < 256 ^ k) :
    xs.foldl (fun n b => 256 * n + b.toNat) acc < 256 ^ (k + xs.length) := by
  induction xs generalizing acc k with
  | nil => simpa using ha
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hacc : 256 * acc + b.toNat < 256 ^ (k + 1) := by
      rw [Nat.pow_succ]
      omega
    have h := ih (256 * acc + b.toNat) (k + 1) hacc
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1 bs.length] using h

theorem bigEndian_lt_pow (xs : List UInt8) :
    bigEndian xs < 256 ^ xs.length := by
  simpa only [bigEndian, Nat.zero_add] using fold_bigEndian_bound xs 0 0 (by decide)

theorem bigEndian_fits (xs : List UInt8) (hlen : xs.length ≤ 8) :
    bigEndian xs < 2 ^ 64 := by
  have h := bigEndian_lt_pow xs
  have hp : 256 ^ xs.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hlen
  omega

theorem byte_zext (b : UInt8) :
    BitVec.zeroExtend 64 b.toBitVec = BitVec.ofNat 64 b.toNat := by
  have hb : b.toBitVec.toNat = b.toNat := rfl
  bv_arith

theorem fold_byte (acc : Nat) (b : UInt8) :
    BitVec.zeroExtend 64 b.toBitVec ||| (BitVec.ofNat 64 acc <<< 8) =
      BitVec.ofNat 64 (256 * acc + b.toNat) := by
  have hb : b.toBitVec.toNat = b.toNat := rfl
  bv_bits

theorem fold_byte_nat (acc : Nat) (b : UInt8) :
    BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 acc <<< 8) =
      BitVec.ofNat 64 (256 * acc + b.toNat) := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  bv_bits

theorem pair_length (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (rev32_64
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32
                    (BitVec.zeroExtend 64 a.toBitVec |||
                      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec <<< 8)))))) >>> 16)) =
      BitVec.ofNat 64 (256 * a.toNat + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by
      unfold rev32_64
      bv_slice
    _ = _ := by bv_bits

theorem long_fields (first : UInt8) (tail : List UInt8) (width size : Nat)
    (hp : 183 < first.toNat) (hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247))
    (hw : width = first.toNat - (if 248 ≤ first.toNat then 247 else 183))
    (hfield : width ≤ tail.length)
    (hzero : (tail.take width).head? ≠ some 0)
    (hval : bigEndian (tail.take width) = size) (hbound : size < 2 ^ 64) :
    outputFields (first :: tail) =
      if size ≤ 55 then (0, 0, 0, 4)
      else if 1 + width + size ≤ (first :: tail).length then
        (if 248 ≤ first.toNat then 1 else 0, size, 1 + width, 0)
      else (0, 0, 0, 1) := by
  have hlo : ¬first.toNat < 128 := by omega
  have hshort : ¬first.toNat ≤ 183 := by omega
  have htake : ¬(tail.take width).length < width := by
    simp only [List.length_take]; omega
  have hbig : ¬2 ^ 64 ≤ size := by omega
  unfold outputFields
  simp only [decodeHeader, hlo, hshort, hl, ↓reduceIte, ← hw, htake, hzero, hval, hbig]
  by_cases hsmall : size ≤ 55
  · simp only [hsmall, ↓reduceIte, RlpError.code]
  · simp only [hsmall, ↓reduceIte, explicitHeader]
    by_cases hfit : 1 + width + size ≤ (first :: tail).length
    · simp only [hfit, ↓reduceIte, decide_eq_true_eq]
    · simp only [hfit, ↓reduceIte, RlpError.code]

end CaseStudies.AlloyRlp.Proofs
