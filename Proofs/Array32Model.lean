module

public import CaseStudies.AlloyRlp.Proofs.Array20Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem array32_fields (payload tail : List UInt8) (hlen : payload.length = 32) :
    arrayFields (decodeArray32 (160 :: (payload ++ tail))) = (payload, 33, 0) := by
  have htake : (payload ++ tail).take 32 = payload := by rw [← hlen, List.take_left]
  simp [decodeArray32, decodeArray, decodeBytes, decodeHeader, explicitHeader,
    Except.bind, Bind.bind, Except.mapError, htake, hlen, arrayFields]

theorem array32_output (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) (consumed error : Nat) :
    pointsToBytes p ((arrayRecord ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], consumed, error)).map UInt8.toBitVec) =
      (p ↦₆₄ (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++ b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) ∗
        (p + 8#64) ↦₆₄ (b15.toBitVec ++ b14.toBitVec ++ b13.toBitVec ++ b12.toBitVec ++ b11.toBitVec ++ b10.toBitVec ++ b9.toBitVec ++ b8.toBitVec) ∗
        (p + 16#64) ↦₆₄ (b23.toBitVec ++ b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec) ∗
        (p + 24#64) ↦₆₄ (b31.toBitVec ++ b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec) ∗
        (p + 32#64) ↦₆₄ BitVec.ofNat 64 consumed ∗
        (p + 40#64) ↦₆₄ BitVec.ofNat 64 error) := by
  simp [pointsTo64_eq_pointsToBytes, arrayRecord, List.map_append, wordLE_bytes,
    pointsToBytes_append, unpack64_pack64, pointsToBytes_cons, pointsToBytes_nil,
    BitVec.add_assoc, sepConj_assoc]

end CaseStudies.AlloyRlp.Proofs
