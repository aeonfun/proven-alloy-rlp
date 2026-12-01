module

public import CaseStudies.AlloyRlp.Proofs.U8Model
public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem u16_loop_byte (a : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.toNat ||| 0#64)) &&&
      65535#64 = BitVec.ofNat 64 a.toNat := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  bv_bits

theorem u16_wide_byte (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 (rev32_64 (BitVec.zeroExtend 64 (b.toBitVec ++ a.toBitVec)))) >>>
          16) >>> 8) &&& 65535#64 = BitVec.ofNat 64 a.toNat := by
  calc
    _ = BitVec.zeroExtend 64 a.toBitVec := by unfold rev32_64; bv_slice
    _ = _ := byte_zext a

theorem u16_wide_pair (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 (rev32_64 (BitVec.zeroExtend 64 (b.toBitVec ++ a.toBitVec)))) >>>
          16) >>> 0) &&& 65535#64 = BitVec.ofNat 64 (256 * a.toNat + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by unfold rev32_64; bv_slice
    _ = _ := by bv_bits

theorem u16_consumed_two (n : BitVec 64) :
    n - (n + 18446744073709551614#64) = 2#64 := by bv_omega

theorem u16_consumed_three (n : BitVec 64) :
    n - (n + 18446744073709551613#64) = 3#64 := by bv_omega

theorem u16_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeU16 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else (first.toNat, 0, 1, 0) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hb : first.toNat < 2^64 := by omega
  by_cases hz : first = 0
  all_goals simp [decodeU16, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz,
    DecodeError.code, RlpError.code, bigEndian, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u16_80_fields (tail : List UInt8) :
    scalarFields (decodeU16 (128 :: tail)) = (0, 0, 1, 0) := by
  simp [decodeU16, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, bigEndian, explicitHeader]

theorem u16_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeU16 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else (second.toNat, 0, 2, 0) := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hb : second.toNat < 2^64 := by omega
  by_cases hp : second.toNat < 128
  · simp [decodeU16, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, DecodeError.code, RlpError.code]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    simp [decodeU16, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz, bigEndian, explicitHeader,
      Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u16_82_fields (a b : UInt8) (tail : List UInt8) :
    scalarFields (decodeU16 (130 :: a :: b :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * a.toNat + b.toNat, 0, 3, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hbound : 256 * a.toNat + b.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU16, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

end CaseStudies.AlloyRlp.Proofs
