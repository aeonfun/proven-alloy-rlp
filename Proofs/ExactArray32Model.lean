module

public import CaseStudies.AlloyRlp.Proofs.Array32Model
public import CaseStudies.AlloyRlp.Proofs.ExactArray32Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem exact_array_error (decode : List UInt8 → DecodeResult (List UInt8))
    (bytes : List UInt8) (e : DecodeError) (h : decode bytes = .error e) :
    decodeExact decode bytes = .error e := by
  simp [decodeExact, h, Except.bind, Bind.bind]

theorem exactArray32_fallback_fields (bytes : List UInt8) (hf : ArrayFallback 32 bytes) :
    arrayFields (decodeExactArray32 bytes) =
      (List.replicate 32 0, 0, scalarErrorCode (arraySlowTag bytes)) := by
  obtain ⟨⟨e, he, hc⟩, _⟩ := array_fallback_model 32 (by decide) bytes hf
  simp [decodeExactArray32, decodeArray32, exact_array_error _ _ _ he, arrayFields, hc]

theorem exactArray32_fields (payload tail : List UInt8) (hlen : payload.length = 32) :
    arrayFields (decodeExactArray32 (160 :: (payload ++ tail))) =
      if tail = [] then (payload, 33, 0) else (List.replicate 32 0, 0, 7) := by
  have htake : (payload ++ tail).take 32 = payload := by rw [← hlen, List.take_left]
  have hself : payload.take 32 = payload := by rw [← hlen, List.take_length]
  by_cases ht : tail = []
  all_goals
    simp [decodeExactArray32, decodeExact, decodeArray32, decodeArray, decodeBytes,
      decodeHeader, explicitHeader, Except.bind, Bind.bind, Except.mapError, htake,
      hlen, arrayFields, ht, DecodeError.code, hself]

theorem arrayRecord_exact32_length (bytes : List UInt8) :
    (arrayRecord (arrayFields (decodeExactArray32 bytes))).length = 48 := by
  unfold decodeExactArray32 decodeExact
  cases hd : decodeArray32 bytes with
  | error e => simp [Except.bind, Bind.bind, arrayFields, arrayRecord, wordLE_length]
  | ok value =>
    rcases value with ⟨payload, consumed⟩
    have h := arrayRecord_decode_length 32 (by decide) bytes
    change (arrayRecord (arrayFields (decodeArray32 bytes))).length = 48 at h
    simp only [hd, arrayFields] at h
    by_cases hc : consumed = bytes.length
    all_goals simp_all [Except.bind, Bind.bind, arrayFields, arrayRecord, wordLE_length]


theorem exact_rechunk32 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) :
    ((p) ↦₆₄ (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++ b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) ∗ (p + 8#64) ↦₆₄ (b15.toBitVec ++ b14.toBitVec ++ b13.toBitVec ++ b12.toBitVec ++ b11.toBitVec ++ b10.toBitVec ++ b9.toBitVec ++ b8.toBitVec) ∗ (p + 16#64) ↦₆₄ (b23.toBitVec ++ b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec) ∗ (p + 24#64) ↦₆₄ (b31.toBitVec ++ b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec)) =
    (pointsToBytes p [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec, b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec] ∗
      (p + 15#64) ↦₆₄ (b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec ++ b15.toBitVec) ∗ (p + 23#64) ↦₆₄ (b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec ++ b23.toBitVec) ∗ (p + 31#64) ↦₈ b31.toBitVec) := by
  simp [pointsTo64_eq_pointsToBytes, unpack64_pack64, pointsToBytes_cons,
    pointsToBytes_nil, sepConj_assoc]

/-- Reframe four stored words as overlapping scalar reads and one SIMD read. -/
theorem SepWP.exact_rechunk32 {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8)
    (hf : P = ((p) ↦₆₄ (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++ b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec) ∗ (p + 8#64) ↦₆₄ (b15.toBitVec ++ b14.toBitVec ++ b13.toBitVec ++ b12.toBitVec ++ b11.toBitVec ++ b10.toBitVec ++ b9.toBitVec ++ b8.toBitVec) ∗ (p + 16#64) ↦₆₄ (b23.toBitVec ++ b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec) ∗ (p + 24#64) ↦₆₄ (b31.toBitVec ++ b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec)) ∗ F := by sep_focus)
    (h : SepWP prog target_pc s ((pointsToBytes p [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec, b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec] ∗
      (p + 15#64) ↦₆₄ (b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec ++ b15.toBitVec) ∗ (p + 23#64) ↦₆₄ (b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec ++ b23.toBitVec) ∗ (p + 31#64) ↦₈ b31.toBitVec) ∗ F) post oom) :
    SepWP prog target_pc s P post oom := by
  rw [hf, CaseStudies.AlloyRlp.Proofs.exact_rechunk32]
  exact h
theorem exact_overlap7 (old : List (BitVec 8)) (hlen : old.length = 7)
    (a b : BitVec 32) :
    ByteSlice.write32 (ByteSlice.write32 old 0 a) 3 b =
      [a.extractLsb' 0 8, a.extractLsb' 8 8, a.extractLsb' 16 8,
       b.extractLsb' 0 8, b.extractLsb' 8 8, b.extractLsb' 16 8, b.extractLsb' 24 8] := by
  apply ByteSlice.ext_getD (by byte_region_len)
  intro i
  intro hi
  have hl : (ByteSlice.write32 (ByteSlice.write32 old 0 a) 3 b).length = 7 := by byte_region_len
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := byte_region_len) only [ByteSlice.getD_write32]
    simp

theorem SepWP.exact_forget_source {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 15)
    (v0 v1 : BitVec 64) (last : BitVec 8)
    (hf : P = ((p ↦ₛ bs) ∗ (p + 15#64) ↦₆₄ v0 ∗ (p + 23#64) ↦₆₄ v1 ∗
      (p + 31#64) ↦₈ last ∗ memRegion (p - 1#64) 1 ∗
      memRegion (p + 32#64) 15) ∗ F := by sep_focus)
    (h : SepWP prog target_pc s (memRegion (p - 1#64) 48 ∗ F) post oom) :
    SepWP prog target_pc s P post oom := by
  rw [hf]
  refine SepWP.weaken_pre (sepConj_mono_left ?_) h
  rw [memRegion_split (p - 1#64) 1 47 (by decide)]
  have ha : p - 1#64 + 1#64 = p := by bv_omega
  rw [ha, memRegion_split p 15 32 (by decide)]
  rw [memRegion_split (p + 15#64) 8 24 (by decide)]
  rw [memRegion_split (p + 15#64 + 8#64) 8 16 (by decide)]
  rw [memRegion_split (p + 15#64 + 8#64 + 8#64) 1 15 (by decide)]
  have hb : (p ↦ₛ bs) ⊢ memRegion p 15 := by
    simpa only [hbs] using pointsToBytes_entails_memRegion p bs
  apply Entails.trans (sepConj_mono_left hb)
  sep_entail

theorem exact_overlap7_rev (old : List (BitVec 8)) (hlen : old.length = 7)
    (a b : BitVec 32) :
    ByteSlice.write32 (ByteSlice.write32 old 3 b) 0 a =
      [a.extractLsb' 0 8, a.extractLsb' 8 8, a.extractLsb' 16 8,
       a.extractLsb' 24 8, b.extractLsb' 8 8, b.extractLsb' 16 8, b.extractLsb' 24 8] := by
  apply ByteSlice.ext_getD (by byte_region_len)
  intro i hi
  have hl : (ByteSlice.write32 (ByteSlice.write32 old 3 b) 0 a).length = 7 := by byte_region_len
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := byte_region_len) only [ByteSlice.getD_write32]
    simp

theorem exact_extract32_0 (a b c d : BitVec 8) :
    BitVec.extractLsb' 0 8 (d ++ c ++ b ++ a) = a := by bv_slice

theorem exact_extract32_1 (a b c d : BitVec 8) :
    BitVec.extractLsb' 8 8 (d ++ c ++ b ++ a) = b := by bv_slice

theorem exact_extract32_2 (a b c d : BitVec 8) :
    BitVec.extractLsb' 16 8 (d ++ c ++ b ++ a) = c := by bv_slice

theorem exact_extract32_3 (a b c d : BitVec 8) :
    BitVec.extractLsb' 24 8 (d ++ c ++ b ++ a) = d := by bv_slice

theorem exact_array32_output (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) (consumed error : Nat) :
    pointsToBytes p ((arrayRecord ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], consumed, error)).map UInt8.toBitVec) =
      (pointsToBytes p [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec, b6.toBitVec] ∗ (p + 7#64) ↦₆₄ (b14.toBitVec ++ b13.toBitVec ++ b12.toBitVec ++ b11.toBitVec ++ b10.toBitVec ++ b9.toBitVec ++ b8.toBitVec ++ b7.toBitVec) ∗ (p + 15#64) ↦₆₄ (b22.toBitVec ++ b21.toBitVec ++ b20.toBitVec ++ b19.toBitVec ++ b18.toBitVec ++ b17.toBitVec ++ b16.toBitVec ++ b15.toBitVec) ∗ (p + 23#64) ↦₆₄ (b30.toBitVec ++ b29.toBitVec ++ b28.toBitVec ++ b27.toBitVec ++ b26.toBitVec ++ b25.toBitVec ++ b24.toBitVec ++ b23.toBitVec) ∗ (p + 31#64) ↦₈ b31.toBitVec ∗
      (p + 32#64) ↦₆₄ BitVec.ofNat 64 consumed ∗ (p + 40#64) ↦₆₄ BitVec.ofNat 64 error) := by
  simp [pointsTo64_eq_pointsToBytes, arrayRecord, List.map_append, wordLE_bytes,
    pointsToBytes_append, unpack64_pack64, pointsToBytes_cons, pointsToBytes_nil,
    BitVec.add_assoc, sepConj_assoc]

theorem exact_array_error_output (p : BitVec 64) (error : Nat) :
    pointsToBytes p ((arrayRecord (List.replicate 32 0, 0, error)).map UInt8.toBitVec) =
      (p ↦ₛ [0#8,0#8,0#8,0#8,0#8,0#8,0#8] ∗
        (p + 7#64) ↦₆₄ 0#64 ∗ (p + 15#64) ↦₆₄ 0#64 ∗
        (p + 23#64) ↦₆₄ 0#64 ∗ (p + 31#64) ↦₈ 0#8 ∗
        (p + 32#64) ↦₆₄ 0#64 ∗ (p + 40#64) ↦₆₄ BitVec.ofNat 64 error) := by
  have hz : (0 : UInt8).toBitVec = 0#8 := rfl
  simpa only [List.replicate_succ, List.replicate_zero, hz, BitVec.zero_append_zero] using
    exact_array32_output p 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 error

end CaseStudies.AlloyRlp.Proofs
