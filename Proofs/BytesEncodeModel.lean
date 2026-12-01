module

public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem encodeBytes_not_one (bytes : List UInt8) (hn : bytes.length ≠ 1) :
    encodeBytes bytes = encodeHeader ⟨false, bytes.length⟩ ++ bytes :=
  encodeBytes_not_single bytes hn

theorem encodeBytes_short (bytes : List UInt8) (hn : bytes.length ≠ 1)
    (hs : bytes.length < 56) :
    encodeBytes bytes = UInt8.ofNat (128 + bytes.length) :: bytes := by
  simp [encodeBytes_not_one bytes hn, encodeHeader, hs]

theorem output_prefix_memRegion (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    pointsToBytes p bs ⊢
      memRegion p n ∗ pointsToBytes (p + BitVec.ofNat 64 n) (bs.drop n) := by
  rw [pointsToBytes_take_drop p n bs hn]
  apply sepConj_mono_left
  have hl : (bs.take n).length = n := by simp only [List.length_take]; omega
  simpa only [hl] using pointsToBytes_entails_memRegion p (bs.take n)

theorem bytes_short_prefix (n : Nat) (hn : n < 56) :
    BitVec.zeroExtend 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 549755814016#64) =
      (UInt8.ofNat (128 + n)).toBitVec := by
  rw [encode_byte_ofNat]
  bv_bits

theorem bytes_long_prefix (k : Nat) (hk : k ≤ 7) :
    BitVec.truncate 8 (BitVec.truncate 32 (8#64 - BitVec.ofNat 64 k) - 73#32) =
      183#8 + BitVec.ofNat 8 (8 - k) := by
  bv_bits

@[simp, arm64_norm, wp_norm] theorem encode_byte_high_bit (b : UInt8) :
    b.toBitVec.getLsbD 7 = decide (128 ≤ b.toNat) := by
  change b.toBitVec.getLsbD 7 = decide (128 ≤ b.toBitVec.toNat)
  bv_bits

end CaseStudies.AlloyRlp.Proofs
