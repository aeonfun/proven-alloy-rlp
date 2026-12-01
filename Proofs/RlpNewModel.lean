module

public import CaseStudies.AlloyRlp.Proofs.RlpNewDecode
public import CaseStudies.AlloyRlp.Proofs.ScalarModel
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNew
open Arm64 Arm64.Obj ProofLib

def newDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpTierCData.drop 1).map fun d =>
    pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCMultiLib.patchedData mpl d))

theorem new_data (mpl : MultiPlacement) :
    alloyRlpTierCMultiLib.dataInit mpl =
      pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata.rlp_new")
        [0, 3, 17, 22, 7, 32, 37, 27, 47, 12, 42] ∗ newDataFrame mpl := by
  have ht : alloyRlpTierCPlacedData0 = [0, 3, 17, 22, 7, 32, 37, 27, 47, 12, 42] := by decide
  simp only [MultiPlacedLib.dataInit, alloyRlpTierCMultiLib, alloyRlpTierCData,
    List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero, sepAll,
    newDataFrame, ↓reduceIte]
  change (pointsToBytesRO _ alloyRlpTierCPlacedData0 ∗ _) = _
  rw [ht]

theorem new_error_cases (bytes : List UInt8) (e : DecodeError) (he : rlpNew bytes = .error e) :
    e = .header .inputTooShort ∨ e = .header .nonCanonicalSingleByte ∨
      e = .header .leadingZero ∨ e = .header .nonCanonicalSize ∨ e = .unexpectedString := by
  unfold rlpNew decodeBytesList decodeBytes at he
  cases hd : decodeHeader bytes with
  | error error =>
    have hbig := decodeHeader_not_big bytes
    cases error <;> simp_all [Except.mapError, Except.bind, Bind.bind]
  | ok value =>
    rcases value with ⟨h, off⟩
    cases h with
    | mk flag size =>
      cases flag <;> simp_all [Except.mapError, Except.bind, Bind.bind]

theorem new_bounds (bytes payload : List UInt8) (consumed : Nat)
    (he : rlpNew bytes = .ok (payload, consumed)) :
    payload.length ≤ consumed ∧ consumed ≤ bytes.length := by
  unfold rlpNew decodeBytesList decodeBytes at he
  cases hd : decodeHeader bytes with
  | error e => simp [hd, Except.mapError, Except.bind, Bind.bind] at he
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    cases h with
    | mk flag size =>
      cases flag <;> simp_all [Except.mapError, Except.bind, Bind.bind]
      rcases he with ⟨rfl, rfl⟩
      simp only [List.length_take, List.length_drop]
      omega

theorem cursorRecord_bytes (p n : Nat) (out : BitVec 64) :
    pointsToBytes out ((rlpCursorRecord p n).map UInt8.toBitVec) =
      pointsTo64 out (BitVec.ofNat 64 p) ∗ pointsTo64 (out + 8#64) (BitVec.ofNat 64 n) := by
  simp only [rlpCursorRecord, List.map_append, pointsToBytes_append, List.length_map,
    wordLE_length, wordLE_bytes, ← pointsTo64_eq_pointsToBytes, BitVec.ofNat_toNat]
  rfl

end CaseStudies.AlloyRlp.Proofs.TCNew
