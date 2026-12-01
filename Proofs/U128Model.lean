module

public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem u128_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeU128 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else (first.toNat, 0, 1, 0) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hb : first.toNat < 2^64 := by omega
  by_cases hz : first = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz,
    DecodeError.code, RlpError.code, bigEndian, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u128_80_fields (tail : List UInt8) :
    scalarFields (decodeU128 (128 :: tail)) = (0, 0, 1, 0) := by
  simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, bigEndian, explicitHeader]

theorem u128_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else (second.toNat, 0, 2, 0) := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hb : second.toNat < 2^64 := by omega
  by_cases hp : second.toNat < 128
  · simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, DecodeError.code, RlpError.code]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz, bigEndian, explicitHeader,
      Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u128_82_fields (a b : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (130 :: a :: b :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * a.toNat + b.toNat, 0, 3, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hbound : 256 * a.toNat + b.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_83_fields (a b c : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (131 :: a :: b :: c :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * a.toNat + b.toNat) + c.toNat, 0, 4, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hbound : 256 * (256 * a.toNat + b.toNat) + c.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_84_fields (a b c d : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (132 :: a :: b :: c :: d :: tail)) =
      if a = 0 then (0, 0, 0, 3) else
        (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat, 0, 5, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have hbound : 256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_85_fields (a b c d e : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (133 :: a :: b :: c :: d :: e :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat, 0, 6, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_86_fields (a b c d e f : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (134 :: a :: b :: c :: d :: e :: f :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat, 0, 7, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hbound : 256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat < 2^64 := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_87_fields (a b c d e f g : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (135 :: a :: b :: c :: d :: e :: f :: g :: tail)) =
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
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_88_fields (a b c d e f g h : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (136 :: a :: b :: c :: d :: e :: f :: g :: h :: tail)) =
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
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader,
    Nat.mod_eq_of_lt hbound, Nat.div_eq_of_lt hbound]

theorem u128_89_fields (a b c d e f g h i : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (137 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat, a.toNat, 10, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat = (a.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) / 2^64 = a.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8a_fields (a b c d e f g h i j : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (138 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat, 256 * (a.toNat) + b.toNat, 11, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat = (256 * (a.toNat) + b.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) / 2^64 = 256 * (a.toNat) + b.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8b_fields (a b c d e f g h i j k : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (139 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat, 256 * (256 * (a.toNat) + b.toNat) + c.toNat, 12, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat = (256 * (256 * (a.toNat) + b.toNat) + c.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) / 2^64 = 256 * (256 * (a.toNat) + b.toNat) + c.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8c_fields (a b c d e f g h i j k l : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (140 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat, 256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat, 13, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat = (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) / 2^64 = 256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8d_fields (a b c d e f g h i j k l m : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (141 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat, 256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat, 14, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hm : m.toNat < 256 := m.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat = (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) / 2^64 = 256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8e_fields (a b c d e f g h i j k l m n : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (142 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat, 256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat, 15, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hm : m.toNat < 256 := m.toBitVec.isLt
  have hn : n.toNat < 256 := n.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat = (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) / 2^64 = 256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_8f_fields (a b c d e f g h i j k l m n o : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (143 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: o :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat, 256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat, 16, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hm : m.toNat < 256 := m.toBitVec.isLt
  have hn : n.toNat < 256 := n.toBitVec.isLt
  have ho : o.toNat < 256 := o.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat = (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) / 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_90_fields (a b c d e f g h i j k l m n o p : UInt8) (tail : List UInt8) :
    scalarFields (decodeU128 (144 :: a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l :: m :: n :: o :: p :: tail)) =
      if a = 0 then (0, 0, 0, 3) else (256 * (256 * (256 * (256 * (256 * (256 * (256 * (i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat, 256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat, 17, 0) := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have he : e.toNat < 256 := e.toBitVec.isLt
  have hf : f.toNat < 256 := f.toBitVec.isLt
  have hg : g.toNat < 256 := g.toBitVec.isLt
  have hh : h.toNat < 256 := h.toBitVec.isLt
  have hi : i.toNat < 256 := i.toBitVec.isLt
  have hj : j.toNat < 256 := j.toBitVec.isLt
  have hk : k.toNat < 256 := k.toBitVec.isLt
  have hl : l.toNat < 256 := l.toBitVec.isLt
  have hm : m.toNat < 256 := m.toBitVec.isLt
  have hn : n.toNat < 256 := n.toBitVec.isLt
  have ho : o.toNat < 256 := o.toBitVec.isLt
  have hp : p.toNat < 256 := p.toBitVec.isLt
  have hlo : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat < 2^64 := by omega
  have hsplit : 256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat = (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) * 2^64 + (256 * (256 * (256 * (256 * (256 * (256 * (256 * (i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat) := by omega
  have hmod : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat) % 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat := by omega
  have hdiv : (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat) / 2^64 = 256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat := by omega
  by_cases hz : a = 0
  all_goals simp [decodeU128, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hz,
    DecodeError.code, RlpError.code, bigEndian, explicitHeader, hmod, hdiv]

theorem u128_consumed_10 (n : BitVec 64) :
    n - (n + 18446744073709551606#64) = 10#64 := by bv_omega

theorem u128_consumed_11 (n : BitVec 64) :
    n - (n + 18446744073709551605#64) = 11#64 := by bv_omega

theorem u128_consumed_12 (n : BitVec 64) :
    n - (n + 18446744073709551604#64) = 12#64 := by bv_omega

theorem u128_consumed_13 (n : BitVec 64) :
    n - (n + 18446744073709551603#64) = 13#64 := by bv_omega

theorem u128_consumed_14 (n : BitVec 64) :
    n - (n + 18446744073709551602#64) = 14#64 := by bv_omega

theorem u128_consumed_15 (n : BitVec 64) :
    n - (n + 18446744073709551601#64) = 15#64 := by bv_omega

theorem u128_consumed_16 (n : BitVec 64) :
    n - (n + 18446744073709551600#64) = 16#64 := by bv_omega

theorem u128_consumed_17 (n : BitVec 64) :
    n - (n + 18446744073709551599#64) = 17#64 := by bv_omega

theorem scalar_ro16_frame (addr : BitVec 64) (a b c d e f g h i j k l m n o p : BitVec 8) (rest : List (BitVec 8)) :
    ((addr) ↦₈ᵣ a ∗
      (addr + 1#64) ↦₈ᵣ b ∗
      (addr + 1#64 + 1#64) ↦₈ᵣ c ∗
      (addr + 1#64 + 1#64 + 1#64) ↦₈ᵣ d ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ e ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ f ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ g ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ h ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ i ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ j ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ k ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ l ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ m ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ n ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ o ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ p ∗
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦ᵣ rest) =
    (addr ↦₆₄ᵣ (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a) ∗
      (addr + 8#64) ↦₆₄ᵣ (p ++ o ++ n ++ m ++ l ++ k ++ j ++ i) ∗ (addr + 16#64) ↦ᵣ rest) := by
  rw [pointsTo64RO_eq_pointsToBytesRO, pointsTo64RO_eq_pointsToBytesRO,
    unpack64_pack64, unpack64_pack64]
  simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, sepConj_assoc]
  have h8 : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 8#64 := by bv_omega
  rw [h8]
  have h16 : addr + 8#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 16#64 := by bv_omega
  rw [h16]

theorem u128_loop_low_2 (a b : UInt8) :
    (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (a.toNat) + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_2 (a : UInt8) :
    BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_3 (a b c : UInt8) :
    (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (a.toNat) + b.toNat) + c.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_3 (a b : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_4 (a b c d : UInt8) :
    (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_4 (a b c : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_5 (a b c d e : UInt8) :
    (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_5 (a b c d : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_6 (a b c d e f : UInt8) :
    (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_6 (a b c d e : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_7 (a b c d e f g : UInt8) :
    (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_7 (a b c d e f : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_8 (a b c d e f g h : UInt8) :
    (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_8 (a b c d e f g : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (0) := by
  simp only [← byte_zext]
  bv_slice

theorem u128_loop_low_9 (a b c d e f g h i : UInt8) :
    (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) := by
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_9 (a b c d e f g h : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (a.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_10 (a b c d e f g h i j : UInt8) :
    (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) := by
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_10 (a b c d e f g h i : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (a.toNat) + b.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_11 (a b c d e f g h i j k : UInt8) :
    (BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) := by
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_11 (a b c d e f g h i j : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (256 * (a.toNat) + b.toNat) + c.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_12 (a b c d e f g h i j k l : UInt8) :
    (BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) := by
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_12 (a b c d e f g h i j k : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_13 (a b c d e f g h i j k l m : UInt8) :
    (BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) := by
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_13 (a b c d e f g h i j k l : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_14 (a b c d e f g h i j k l m n : UInt8) :
    (BitVec.ofNat 64 n.toNat ||| ((BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) := by
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  have hn : n.toBitVec.toNat = n.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec ++ n.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_14 (a b c d e f g h i j k l m : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_low_15 (a b c d e f g h i j k l m n o : UInt8) :
    (BitVec.ofNat 64 o.toNat ||| ((BitVec.ofNat 64 n.toNat ||| ((BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) := by
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  have hn : n.toBitVec.toNat = n.toNat := rfl
  have ho : o.toBitVec.toNat = o.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec ++ n.toBitVec ++ o.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_loop_high_15 (a b c d e f g h i j k l m n : UInt8) :
    BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((BitVec.truncate 64 ((0#64 ++ BitVec.ofNat 64 a.toNat) >>> 56) ++ (BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) ++ (BitVec.ofNat 64 n.toNat ||| ((BitVec.ofNat 64 m.toNat ||| ((BitVec.ofNat 64 l.toNat ||| ((BitVec.ofNat 64 k.toNat ||| ((BitVec.ofNat 64 j.toNat ||| ((BitVec.ofNat 64 i.toNat ||| ((BitVec.ofNat 64 h.toNat ||| ((BitVec.ofNat 64 g.toNat ||| ((BitVec.ofNat 64 f.toNat ||| ((BitVec.ofNat 64 e.toNat ||| ((BitVec.ofNat 64 d.toNat ||| ((BitVec.ofNat 64 c.toNat ||| ((BitVec.ofNat 64 b.toNat ||| (BitVec.ofNat 64 a.toNat &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8) &&& 72057594037927935#64) <<< 8)) >>> 56) = BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) := by
  have ha : a.toBitVec.toNat = a.toNat := rfl
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (a.toBitVec ++ b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec) := by
      simp only [← byte_zext]
      bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_9 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 8 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 56) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) := by
  have hb : b.toBitVec.toNat = b.toNat := rfl
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (b.toBitVec ++ c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_10 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 16 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 48) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) := by
  have hc : c.toBitVec.toNat = c.toNat := rfl
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (c.toBitVec ++ d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_11 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 24 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 40) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) := by
  have hd : d.toBitVec.toNat = d.toNat := rfl
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (d.toBitVec ++ e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_12 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 32 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 32) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (e.toNat) + f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) := by
  have he : e.toBitVec.toNat = e.toNat := rfl
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (e.toBitVec ++ f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_13 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 40 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 24) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (f.toNat) + g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) := by
  have hf : f.toBitVec.toNat = f.toNat := rfl
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (f.toBitVec ++ g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_14 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 48 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 16) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (g.toNat) + h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) := by
  have hg : g.toBitVec.toNat = g.toNat := rfl
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  have hn : n.toBitVec.toNat = n.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (g.toBitVec ++ h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec ++ n.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_15 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 56 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 8) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (h.toNat) + i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) := by
  have hh : h.toBitVec.toNat = h.toNat := rfl
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  have hn : n.toBitVec.toNat = n.toNat := rfl
  have ho : o.toBitVec.toNat = o.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (h.toBitVec ++ i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec ++ n.toBitVec ++ o.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

theorem u128_wide_low_16 (a b c d e f g h i j k l m n o p : UInt8) :
    (rev64 (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++ d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec) <<< 64 ||| rev64 (p.toBitVec ++ o.toBitVec ++ n.toBitVec ++ m.toBitVec ++ l.toBitVec ++ k.toBitVec ++ j.toBitVec ++ i.toBitVec) >>> 0) =
      BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * (i.toNat) + j.toNat) + k.toNat) + l.toNat) + m.toNat) + n.toNat) + o.toNat) + p.toNat) := by
  have hi : i.toBitVec.toNat = i.toNat := rfl
  have hj : j.toBitVec.toNat = j.toNat := rfl
  have hk : k.toBitVec.toNat = k.toNat := rfl
  have hl : l.toBitVec.toNat = l.toNat := rfl
  have hm : m.toBitVec.toNat = m.toNat := rfl
  have hn : n.toBitVec.toNat = n.toNat := rfl
  have ho : o.toBitVec.toNat = o.toNat := rfl
  have hp : p.toBitVec.toNat = p.toNat := rfl
  calc
    _ = BitVec.zeroExtend 64 (i.toBitVec ++ j.toBitVec ++ k.toBitVec ++ l.toBitVec ++ m.toBitVec ++ n.toBitVec ++ o.toBitVec ++ p.toBitVec) := by unfold rev64; bv_slice
    _ = _ := by bv_bits

end CaseStudies.AlloyRlp.Proofs
