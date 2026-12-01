module

public import CaseStudies.AlloyRlp.Proofs.U16Model
public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem u32_wide_1 (a b c d : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (rev32_64 (BitVec.zeroExtend 64 (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))) >>> 24) =
      BitVec.ofNat 64 (a.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec) := by unfold rev32_64; bv_slice
    _ = _ := by bv_bits

theorem u32_wide_2 (a b c d : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (rev32_64 (BitVec.zeroExtend 64 (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))) >>> 16) =
      BitVec.ofNat 64 (256 * (a.toNat) + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by unfold rev32_64; bv_slice
    _ = _ := by bv_bits

theorem u32_wide_3 (a b c d : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (rev32_64 (BitVec.zeroExtend 64 (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))) >>> 8) =
      BitVec.ofNat 64 (256 * (256 * (a.toNat) + b.toNat) + c.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec) := by unfold rev32_64; bv_slice
    _ = _ := by bv_bits

theorem u32_wide_4 (a b c d : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (rev32_64 (BitVec.zeroExtend 64 (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))) >>> 0) =
      BitVec.ofNat 64 (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec) := by unfold rev32_64; bv_slice
    _ = _ := by bv_bits

theorem scalar_ro4_frame (addr : BitVec 64) (a b c d : BitVec 8) (rest : List (BitVec 8)) :
    (addr ↦₈ᵣ a ∗ (addr + 1#64) ↦₈ᵣ b ∗
      (addr + 1#64 + 1#64) ↦₈ᵣ c ∗ (addr + 1#64 + 1#64 + 1#64) ↦₈ᵣ d ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64) ↦ᵣ rest) =
    (addr ↦₃₂ᵣ (d ++ c ++ b ++ a) ∗ (addr + 4#64) ↦ᵣ rest) := by
  rw [pointsTo32RO_eq_pointsToBytesRO, unpack32_pack32]
  simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, sepConj_assoc]
  have haddr : addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 := by bv_omega
  rw [haddr]

theorem u32_loop_1 (a : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.toNat ||| 0#64)) = BitVec.ofNat 64 (a.toNat) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  bv_bits

theorem u32_loop_2 (a b : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 b.toNat ||| BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 a.toNat ||| 0#64)) <<< 8))) = BitVec.ofNat 64 (256 * (a.toNat) + b.toNat) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  bv_bits

theorem u32_loop_3 (a b c : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.toNat ||| BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 b.toNat ||| BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 a.toNat ||| 0#64)) <<< 8))) <<< 8))) = BitVec.ofNat 64 (256 * (256 * (a.toNat) + b.toNat) + c.toNat) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  bv_bits

theorem scalar_consumed (n k : BitVec 64) : n - (n - k) = k := by bv_omega

theorem u32_consumed_four (n : BitVec 64) :
    n - (n + 18446744073709551612#64) = 4#64 := by bv_omega

theorem u32_consumed_five (n : BitVec 64) :
    n - (n + 18446744073709551611#64) = 5#64 := by bv_omega

theorem u32_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeU32 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else (first.toNat, 0, 1, 0) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hb : first.toNat < 2^64 := by omega
  by_cases hz : first = 0
  all_goals simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz,
    DecodeError.code, RlpError.code, bigEndian, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u32_80_fields (tail : List UInt8) :
    scalarFields (decodeU32 (128 :: tail)) = (0, 0, 1, 0) := by
  simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, bigEndian, explicitHeader]

theorem u32_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeU32 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else (second.toNat, 0, 2, 0) := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hb : second.toNat < 2^64 := by omega
  by_cases hp : second.toNat < 128
  · simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, DecodeError.code, RlpError.code]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz, bigEndian, explicitHeader,
      Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u32_82_fields (a b : UInt8) (tail : List UInt8) :
    scalarFields (decodeU32 (130 :: a :: b :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * a.toNat + b.toNat, 0, 3, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hbound : 256 * a.toNat + b.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u32_83_fields (a b c : UInt8) (tail : List UInt8) :
    scalarFields (decodeU32 (131 :: a :: b :: c :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * a.toNat + b.toNat) + c.toNat, 0, 4, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hbound : 256 * (256 * a.toNat + b.toNat) + c.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u32_84_fields (a b c d : UInt8) (tail : List UInt8) :
    scalarFields (decodeU32 (132 :: a :: b :: c :: d :: tail)) =
      if a = 0 then (0, 0, 0, 3) else
        (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat, 0, 5, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have hbound : 256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU32, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

end CaseStudies.AlloyRlp.Proofs
