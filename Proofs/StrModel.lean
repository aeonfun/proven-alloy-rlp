module

public import CaseStudies.AlloyRlp.Proofs.PayloadModel
public import CaseStudies.AlloyRlp.Proofs.Utf8Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def strFields (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  let (flag, size, off, err) := outputFields bytes
  if err = 0 then
    if flag = 0 then
      if Utf8Valid ((bytes.drop off).take size) then (off, size, off + size, 0)
      else (0, 0, 0, 11)
    else (0, 0, 0, 9)
  else (0, 0, 0, err)

theorem strFields_eq (bytes : List UInt8) :
    strFields bytes = sliceFields (decodeStr bytes) := by
  unfold strFields outputFields decodeStr decodeBytes
  cases hd : decodeHeader bytes with
  | error e =>
    cases e <;> simp [Except.mapError, Bind.bind, Except.bind,
      RlpError.code, DecodeError.code, sliceFields]
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    have hl : ((bytes.drop off).take h.payloadLength).length = h.payloadLength := by
      simp only [List.length_take, List.length_drop]
      omega
    cases h with
    | mk flag size =>
      cases flag <;>
        simp [Except.mapError, Bind.bind, Except.bind, sliceFields, DecodeError.code, hl]
      split <;> simp_all [sliceFields, hl, DecodeError.code]

theorem str_payload_bound {bytes : List UInt8} {size off : Nat}
    (h : outputFields bytes = (0, size, off, 0)) :
    off + size ≤ bytes.length := by
  unfold outputFields at h
  cases hd : decodeHeader bytes with
  | error e => cases e <;> simp_all [RlpError.code]
  | ok value =>
    rcases value with ⟨header, offset⟩
    have hb := decodeHeader_bounds bytes header offset hd
    simp only [hd, Prod.mk.injEq] at h
    omega

def strDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpData.take 5).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpMultiLib.patchedData mpl d))

theorem str_data (mpl : MultiPlacement) :
    alloyRlpMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "core:.rodata..Lanon.208")
        VerifiedLibraries.RustStd.corePlacedData1 ∗ strDataFrame mpl := by
  simp only [MultiPlacedLib.dataInit, alloyRlpMultiLib, alloyRlpData,
    List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, sepAll, strDataFrame,
    ↓reduceIte]
  rw [← utf8_table_eq]
  change (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ pointsToBytesRO _ alloyRlpPlacedData5) = _
  ac_rfl

end CaseStudies.AlloyRlp.Proofs
