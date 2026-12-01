module

public import CaseStudies.AlloyRlp.Proofs.ScalarModel
public import CaseStudies.AlloyRlp.Proofs.Bool

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem u8_fallback_fields (bytes : List UInt8) (hf : U8Fallback bytes) :
    scalarFields (decodeU8 bytes) = (0, 0, 0, scalarErrorCode (u8SlowTag bytes)) := by
  obtain ⟨⟨e, he, hc⟩, _⟩ := u8_fallback_model bytes hf
  simp [scalarFields, he, hc]

theorem u8_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeU8 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else (first.toNat, 0, 1, 0) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hb : first.toNat < 2^64 := by omega
  by_cases hz : first = 0
  all_goals simp [decodeU8, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz,
    DecodeError.code, RlpError.code, bigEndian, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

theorem u8_80_fields (tail : List UInt8) :
    scalarFields (decodeU8 (128 :: tail)) = (0, 0, 1, 0) := by
  simp [decodeU8, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind, scalarFields, bigEndian, explicitHeader]

theorem u8_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeU8 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else (second.toNat, 0, 2, 0) := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hb : second.toNat < 2^64 := by omega
  by_cases hp : second.toNat < 128
  · simp [decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, DecodeError.code, RlpError.code]
  · have hz : second ≠ 0 := by intro h; subst second; simp at hp
    simp [decodeU8, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, scalarFields, hp, hz, bigEndian, explicitHeader,
      Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb]

def u8DataFrame (mpl : MultiPlacement) : SepProp :=
  pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool")
    alloyRlpPlacedData0 ∗
  sepAll ((alloyRlpData.drop 2).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpMultiLib.patchedData mpl d))

theorem u8_data (mpl : MultiPlacement) :
    alloyRlpMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8")
        alloyRlpPlacedData1 ∗ u8DataFrame mpl := by
  rw [bool_data]
  change (_ ∗ (_ ∗ _)) = (_ ∗ (_ ∗ _))
  ac_rfl

theorem u8_table_length : alloyRlpPlacedData1.length = 80 := by decide

end CaseStudies.AlloyRlp.Proofs
