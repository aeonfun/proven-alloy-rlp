module

public import CaseStudies.AlloyRlp.Proofs.RlpNextSlow
public import CaseStudies.AlloyRlp.Proofs.RlpNewModel
public import CaseStudies.AlloyRlp.Proofs.U64Model
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNext
open Arm64 Arm64.Obj ProofLib

theorem u64_bound (bytes : List UInt8) (v n : Nat) (hd : decodeU64 bytes = .ok (v, n)) :
    v < 2^64 := by
  unfold decodeU64 decodeUInt at hd
  cases he : decodeBytes false bytes with
  | error e => simp [he, Except.bind, Bind.bind] at hd
  | ok value =>
    rcases value with ⟨payload, consumed⟩
    simp only [he, Except.bind, Bind.bind] at hd
    split at hd
    · contradiction
    · rename_i hlen
      split at hd
      · contradiction
      · cases hd
        exact bigEndian_fits payload (by omega)

def nextFieldsModel (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  if bytes = [] then (0, 0, 0, 0) else
    let (v, _, n, e) := scalarFields (decodeU64 bytes)
    (v, if e = 0 then 1 else 0, n, e)

theorem next_fields (bytes : List UInt8) : rlpNextFields bytes = nextFieldsModel bytes := by
  cases bytes with
  | nil => rfl
  | cons first tail =>
    cases hd : decodeU64 (first :: tail) with
    | error e =>
      have hne : e.code ≠ 0 := by
        cases e <;> try decide
        rename_i er; cases er <;> decide
      simp [rlpNextFields, rlpNextU64, nextFieldsModel, hd, scalarFields, Except.map, hne]
    | ok value =>
      rcases value with ⟨v, n⟩
      have hv := u64_bound (first :: tail) v n hd
      simp [rlpNextFields, rlpNextU64, nextFieldsModel, hd, scalarFields, Except.map,
        Nat.mod_eq_of_lt hv]

theorem next_advance (bytes : List UInt8) :
    rlpNextAdvance bytes = (nextFieldsModel bytes).2.2.1 := by
  cases bytes with
  | nil => rfl
  | cons first tail =>
    cases hd : decodeU64 (first :: tail) with
    | error e => simp [rlpNextAdvance, rlpNextU64, nextFieldsModel, hd, scalarFields, Except.map]
    | ok value =>
      rcases value with ⟨v, n⟩
      simp [rlpNextAdvance, rlpNextU64, nextFieldsModel, hd, scalarFields, Except.map]

def nextDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpTierCData.take 2 ++ alloyRlpTierCData.drop 3).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCMultiLib.patchedData mpl d))

theorem next_data (mpl : MultiPlacement) :
    alloyRlpTierCMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_get_next_u64")
        alloyRlpPlacedData1 ∗ nextDataFrame mpl := by
  have ht : alloyRlpTierCPlacedData2 = alloyRlpPlacedData1 := by decide
  simp only [MultiPlacedLib.dataInit, alloyRlpTierCMultiLib, alloyRlpTierCData,
    List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    sepAll, nextDataFrame, ↓reduceIte]
  change (_ ∗ _ ∗ pointsToBytesRO _ alloyRlpTierCPlacedData2 ∗ _) = _
  rw [ht]
  ac_rfl

theorem clz_width (v : BitVec 64) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 8)
    (hlo : 2^(8*(k-1)) ≤ v.toNat) (hhi : v.toNat < 2^(8*k)) :
    v.clz >>> 3 = BitVec.ofNat 64 (8 - k) := by
  have hnz : v.toNat ≠ 0 := by
    have hp := Nat.two_pow_pos (8*(k-1)); omega
  have hl := (Nat.le_log2 hnz).2 hlo
  have hh := (Nat.log2_lt hnz).2 hhi
  have hd : v.toNat.log2 / 8 = k - 1 := by omega
  rw [clz_bytes v hnz, hd]
  congr 1
  omega
@[simp, wp_norm] theorem next_clz_1 (a : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 a.toNat).clz >>> 3 = 7#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hb : a.toNat < 2^64 := by omega
  apply clz_width _ 1 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_2 (a b : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * a.toNat + b.toNat)).clz >>> 3 = 6#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hb : (256 * a.toNat + b.toNat) < 2^64 := by omega
  apply clz_width _ 2 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_3 (a b c : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * a.toNat + b.toNat) + c.toNat)).clz >>> 3 = 5#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hb : (256 * (256 * a.toNat + b.toNat) + c.toNat) < 2^64 := by omega
  apply clz_width _ 3 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_4 (a b c d : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat)).clz >>> 3 = 4#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have hb : (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) < 2^64 := by omega
  apply clz_width _ 4 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_5 (a b c d e : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat)).clz >>> 3 = 3#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) < 2^64 := by omega
  apply clz_width _ 5 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_6 (a b c d e f : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat)).clz >>> 3 = 2#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) < 2^64 := by omega
  apply clz_width _ 6 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_7 (a b c d e f g : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat)).clz >>> 3 = 1#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hgb : g.toNat < 256 := g.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) < 2^64 := by omega
  apply clz_width _ 7 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_8 (a b c d e f g h : UInt8) (ha : a ≠ 0) :
    (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat)).clz >>> 3 = 0#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hgb : g.toNat < 256 := g.toBitVec.isLt
  have hhb : h.toNat < 256 := h.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) < 2^64 := by omega
  apply clz_width _ 8 (by decide)
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega

@[simp, wp_norm] theorem next_clz_byte (a : UInt8) :
    (BitVec.ofNat 64 a.toNat).clz >>> 3 = if a = 0 then 8#64 else 7#64 := by
  by_cases ha : a = 0
  · subst a; decide
  · simpa only [ha, ↓reduceIte] using next_clz_1 a ha

@[simp, wp_norm] theorem next_count_byte (a : UInt8) :
    (if (128#64).ule (BitVec.ofNat 64 a.toNat) = true then
      9#64 - (BitVec.ofNat 64 a.toNat).clz >>> 3 else 1#64) =
        if a.toNat < 128 then 1#64 else 2#64 := by
  have hb : a.toNat < 2^64 := by have hab : a.toNat < 256 := a.toBitVec.isLt; omega
  by_cases hl : a.toNat < 128
  · have hc : (128#64).ule (BitVec.ofNat 64 a.toNat) = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      have hh := BitVec.ule_iff_le.mp hc
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at hh
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hl]
  · have hc : (128#64).ule (BitVec.ofNat 64 a.toNat) = true := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; omega
    have ha : a ≠ 0 := by intro he; subst a; simp at hl
    simp only [hc, ↓reduceIte, next_clz_1 a ha, hl]
    decide
@[simp, wp_norm] theorem next_count_2 (a b : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * a.toNat + b.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * a.toNat + b.toNat)).clz >>> 3 else 1#64) = 3#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hb : (256 * a.toNat + b.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * a.toNat + b.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * a.toNat + b.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_2 a b ha]
  decide
@[simp, wp_norm] theorem next_count_3 (a b c : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * a.toNat + b.toNat) + c.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * a.toNat + b.toNat) + c.toNat)).clz >>> 3 else 1#64) = 4#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hb : (256 * (256 * a.toNat + b.toNat) + c.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * a.toNat + b.toNat) + c.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * a.toNat + b.toNat) + c.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_3 a b c ha]
  decide
@[simp, wp_norm] theorem next_count_4 (a b c d : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat)).clz >>> 3 else 1#64) = 5#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have hb : (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_4 a b c d ha]
  decide
@[simp, wp_norm] theorem next_count_5 (a b c d e : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat)).clz >>> 3 else 1#64) = 6#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_5 a b c d e ha]
  decide
@[simp, wp_norm] theorem next_count_6 (a b c d e f : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat)).clz >>> 3 else 1#64) = 7#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_6 a b c d e f ha]
  decide
@[simp, wp_norm] theorem next_count_7 (a b c d e f g : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat)).clz >>> 3 else 1#64) = 8#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hgb : g.toNat < 256 := g.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_7 a b c d e f g ha]
  decide
@[simp, wp_norm] theorem next_count_8 (a b c d e f g h : UInt8) (ha : a ≠ 0) :
    (if (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat)) = true then
      9#64 - (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat)).clz >>> 3 else 1#64) = 9#64 := by
  have han : a.toNat ≠ 0 := by
    intro he; apply ha; exact UInt8.toNat_inj.mp he
  have hab : a.toNat < 256 := a.toBitVec.isLt
  have hbb : b.toNat < 256 := b.toBitVec.isLt
  have hcb : c.toNat < 256 := c.toBitVec.isLt
  have hdb : d.toNat < 256 := d.toBitVec.isLt
  have heb : e.toNat < 256 := e.toBitVec.isLt
  have hfb : f.toNat < 256 := f.toBitVec.isLt
  have hgb : g.toNat < 256 := g.toBitVec.isLt
  have hhb : h.toNat < 256 := h.toBitVec.isLt
  have hb : (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat) < 2^64 := by omega
  have hlo : 128 ≤ 256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat := by omega
  have hc : (128#64).ule (BitVec.ofNat 64 (256 * (256 * (256 * (256 * (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat)) = true := by
    simpa only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using hlo
  simp only [hc, ↓reduceIte, next_clz_8 a b c d e f g h ha]
  decide

@[simp, wp_norm] theorem next_count_byte_hi (a : UInt8) (ha : ¬a.toNat < 128) :
    (if (128#64).ule (BitVec.ofNat 64 a.toNat) = true then
      9#64 - (if a = 0 then 8#64 else 7#64) else 1#64) = 2#64 := by
  simpa only [next_clz_byte, ha, ↓reduceIte] using next_count_byte a

end CaseStudies.AlloyRlp.Proofs.TCNext
