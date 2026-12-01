module

public import CaseStudies.AlloyRlp.Proofs.U32Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

def u64ModeArgs (exact : Bool) (bytes : List UInt8) (m : CallMemory) :
    List (Reg × BitVec 64) :=
  decoderArgs bytes m ++ [(.gpr 3#5, if exact then 1#64 else 0#64)]

def u64ModeSpec (mpl : Obj.MultiPlacement) (exact : Bool) (bytes initial : List UInt8) :
    Spec CallMemory :=
  let fields := scalarFields ((if exact then decodeExactU64 else decodeU64) bytes)
  callSpec mpl (u64ModeArgs exact bytes) bytes initial (fields.2.2.2, fourWords fields)
    (initial.length = (fourWords fields).length) 1 8
theorem u64_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeU64 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else (first.toNat, 0, 1, 0) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hb : first.toNat < 2^64 := by omega
  by_cases hz : first = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz,
    DecodeError.code, RlpError.code, bigEndian, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u64_80_fields (tail : List UInt8) :
    scalarFields (decodeU64 (128 :: tail)) = (0, 0, 1, 0) := by
  simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, bigEndian, explicitHeader]

theorem u64_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else (second.toNat, 0, 2, 0) := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hb : second.toNat < 2^64 := by omega
  by_cases hp : second.toNat < 128
  · simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, DecodeError.code, RlpError.code]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz, bigEndian, explicitHeader,
      Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u64_82_fields (a b : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (130 :: a :: b :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * a.toNat + b.toNat, 0, 3, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hbound : 256 * a.toNat + b.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_83_fields (a b c : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (131 :: a :: b :: c :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * a.toNat + b.toNat) + c.toNat, 0, 4, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hbound : 256 * (256 * a.toNat + b.toNat) + c.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_84_fields (a b c d : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (132 :: a :: b :: c :: d :: tail)) =
      if a = 0 then (0, 0, 0, 3) else
        (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat, 0, 5, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have hbound : 256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_85_fields (a b c d e : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (133 :: a :: b :: c :: d :: e :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat, 0, 6, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_86_fields (a b c d e f : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (134 :: a :: b :: c :: d :: e :: f :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat, 0, 7, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_87_fields (a b c d e f g : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (135 :: a :: b :: c :: d :: e :: f :: g :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat, 0, 8, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_88_fields (a b c d e f g h : UInt8) (tail : List UInt8) :
    scalarFields (decodeU64 (136 :: a :: b :: c :: d :: e :: f :: g :: h :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat, 0, 9, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u64_wide_1 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 56 =
      BitVec.ofNat 64 (a.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_2 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 48 =
      BitVec.ofNat 64 (256 * (a.toNat) + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_3 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 40 =
      BitVec.ofNat 64 (256 * (256 * (a.toNat) + b.toNat) + c.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_4 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 32 =
      BitVec.ofNat 64 (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_5 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 24 =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_6 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 16 =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_7 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 8 =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u64_wide_8 (a b c d e f g h : UInt8) :
    rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) >>> 0 =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem scalar_ro8_frame (addr : BitVec 64) (a b c d e f g h : BitVec 8) (rest : List (BitVec 8)) :
    ((addr) ↦₈ᵣ a ∗
      (addr + 1#64) ↦₈ᵣ b ∗
      (addr + 1#64 + 1#64) ↦₈ᵣ c ∗
      (addr + 1#64 + 1#64 + 1#64) ↦₈ᵣ d ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ e ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ f ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ g ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ h ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦ᵣ rest) =
    (addr ↦₆₄ᵣ (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a) ∗ (addr + 8#64) ↦ᵣ rest) := by
  rw [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64]
  simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, sepConj_assoc]
  have haddr : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 8#64 := by bv_omega
  rw [haddr]

theorem u64_consumed_6 (n : BitVec 64) :
    n - (n + 18446744073709551610#64) = 6#64 := by bv_omega

theorem u64_consumed_7 (n : BitVec 64) :
    n - (n + 18446744073709551609#64) = 7#64 := by bv_omega

theorem u64_consumed_8 (n : BitVec 64) :
    n - (n + 18446744073709551608#64) = 8#64 := by bv_omega

theorem u64_consumed_9 (n : BitVec 64) :
    n - (n + 18446744073709551607#64) = 9#64 := by bv_omega

end CaseStudies.AlloyRlp.Proofs
