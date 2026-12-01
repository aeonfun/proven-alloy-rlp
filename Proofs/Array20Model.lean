module

public import CaseStudies.AlloyRlp.Proofs.ArrayModel
public import CaseStudies.AlloyRlp.Proofs.U128Model
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem array_fallback_fields (size : Nat) (hs : 2 ≤ size ∧ size ≤ 55)
    (bytes : List UInt8) (hf : ArrayFallback size bytes) :
    arrayFields (decodeArray size bytes) =
      (List.replicate 32 0, 0, scalarErrorCode (arraySlowTag bytes)) := by
  obtain ⟨⟨e, he, hc⟩, _⟩ := array_fallback_model size hs bytes hf
  simp [arrayFields, he, hc]

theorem arrayRecord_decode_length (size : Nat) (hs : size ≤ 32) (bytes : List UInt8) :
    (arrayRecord (arrayFields (decodeArray size bytes))).length = 48 := by
  unfold decodeArray
  cases hd : decodeBytes false bytes with
  | error e => simp [Except.bind, Bind.bind, arrayFields, arrayRecord, wordLE_length]
  | ok value =>
    rcases value with ⟨payload, consumed⟩
    by_cases he : payload.length = size
    all_goals simp [Except.bind, Bind.bind, he, arrayFields, arrayRecord, wordLE_length]
    omega

theorem array20_fields (payload tail : List UInt8) (hlen : payload.length = 20) :
    arrayFields (decodeArray20 (148 :: (payload ++ tail))) =
      (payload ++ List.replicate 12 0, 21, 0) := by
  have htake : (payload ++ tail).take 20 = payload := by
    rw [← hlen, List.take_left]
  simp [decodeArray20, decodeArray, decodeBytes, decodeHeader, explicitHeader,
    Except.bind, Bind.bind, Except.mapError, htake, hlen, arrayFields]

theorem array_points128 (p : BitVec 64) (hi lo : BitVec 64) :
    (p ↦₁₂₈ (hi ++ lo)) =
      (p ↦₆₄ lo ∗ (p + 8#64) ↦₆₄ hi) := by
  simp [pointsTo128]

theorem array_ro128 (p : BitVec 64) (hi lo : BitVec 64) :
    (p ↦₁₂₈ᵣ (hi ++ lo)) =
      (p ↦₆₄ᵣ lo ∗ (p + 8#64) ↦₆₄ᵣ hi) := by
  simp [pointsTo128RO]

theorem array_ro16_frame (addr : BitVec 64) (a b c d e f g h i j k l m n o p : BitVec 8) (R : SepProp) :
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
      (addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) ↦₈ᵣ p ∗ R) =
    (addr ↦₁₂₈ᵣ ((p ++ o ++ n ++ m ++ l ++ k ++ j ++ i) ++ (h ++ g ++ f ++ e ++ d ++ c ++ b ++ a)) ∗ R) := by
  rw [array_ro128, pointsTo64RO_eq_pointsToBytesRO, pointsTo64RO_eq_pointsToBytesRO,
    unpack64_pack64, unpack64_pack64]
  simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, sepConj_assoc]
  have h8 : addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 8#64 := by bv_omega
  rw [h8]

theorem array_join_4_8_4 (p : BitVec 64) (a : BitVec 32) (b : BitVec 64) (c : BitVec 32) :
    (p ↦₃₂ a ∗ (p + 4#64) ↦₆₄ b ∗ (p + 4#64 + 8#64) ↦₃₂ c) =
      (p ↦₆₄ (BitVec.truncate 32 b ++ a) ∗
        (p + 8#64) ↦₆₄ (c ++ BitVec.truncate 32 (b >>> 32))) := by
  have hb : unpack32 a ++ unpack64 b ++ unpack32 c =
      unpack64 (BitVec.truncate 32 b ++ a) ++
        unpack64 (c ++ BitVec.truncate 32 (b >>> 32)) := by
    simp only [unpack32, unpack64, List.cons_append, List.nil_append, List.cons.injEq]
    repeat' constructor
    all_goals bv_slice
  have hl32 (v : BitVec 32) : (unpack32 v).length = 4 := rfl
  have hl64 (v : BitVec 64) : (unpack64 v).length = 8 := rfl
  have he := congrArg (pointsToBytes p) hb
  simpa [pointsToBytes_append, hl32, hl64, BitVec.add_assoc, sepConj_assoc,
    ← pointsTo32_eq_pointsToBytes, ← pointsTo64_eq_pointsToBytes] using he

theorem array20_output (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : UInt8) (consumed error : Nat) :
    pointsToBytes p ((arrayRecord ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] ++ List.replicate 12 0, consumed, error)).map UInt8.toBitVec) =
      (p ↦₆₄ (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++ b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) ∗
        (p + 8#64) ↦₆₄ (b15.toBitVec ++ b14.toBitVec ++ b13.toBitVec ++ b12.toBitVec ++ b11.toBitVec ++ b10.toBitVec ++ b9.toBitVec ++ b8.toBitVec) ∗
        (p + 16#64) ↦₆₄ (0#32 ++ (b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec)) ∗
        (p + 24#64) ↦₆₄ 0#64 ∗
        (p + 32#64) ↦₆₄ BitVec.ofNat 64 consumed ∗
        (p + 40#64) ↦₆₄ BitVec.ofNat 64 error) := by
  have hpack : unpack64 (0#32 ++ (b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec)) =
      [b16.toBitVec, b17.toBitVec, b18.toBitVec, b19.toBitVec, 0, 0, 0, 0] := by
    simp only [unpack64, List.cons.injEq]
    repeat' constructor
    all_goals bv_slice
  have hzero : unpack64 0#64 = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  simp [pointsTo64_eq_pointsToBytes, arrayRecord, List.map_append, wordLE_bytes,
    pointsToBytes_append, hpack, unpack64_pack64, hzero, List.replicate_succ,
    pointsToBytes_cons, pointsToBytes_nil, BitVec.add_assoc, sepConj_assoc]

theorem array_error_output (p : BitVec 64) (error : Nat) :
    pointsToBytes p ((arrayRecord (List.replicate 32 0, 0, error)).map UInt8.toBitVec) =
      (p ↦₆₄ 0#64 ∗ (p + 8#64) ↦₆₄ 0#64 ∗ (p + 16#64) ↦₆₄ 0#64 ∗
        (p + 24#64) ↦₆₄ 0#64 ∗ (p + 32#64) ↦₆₄ 0#64 ∗
        (p + 40#64) ↦₆₄ BitVec.ofNat 64 error) := by
  simpa [List.replicate_succ] using
    array20_output p 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 error

end CaseStudies.AlloyRlp.Proofs
