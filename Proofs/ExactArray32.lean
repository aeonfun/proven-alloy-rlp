module

public import CaseStudies.AlloyRlp.Proofs.Array32Slow
public import CaseStudies.AlloyRlp.Proofs.ExactArray32Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem exactArray32_fast [RlpPlaced] (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) (tail initial : List UInt8) :
    let prog := rlpPC12.rebase rlpPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_exact_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeExactArray32 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeExactArray32 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail)))).length by assumption).trans
      (arrayRecord_exact32_length _)
  have hlength : 33 ≤ (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length := by simp
  have hlength_ne : BitVec.ofNat 64 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length ≠ 0#64 := by bv_arith
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 48 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  have hbound : (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length < 2^64 := by omega
  have hguard : ConditionHolds .HI (addsPState64
      (BitVec.ofNat 64 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length - 33#64) 33#64) = false := by
    rw [conditionHolds_hi_addsPState64]
    bv_arith
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre => rw [array_ro16_frame (a.input + 1#64)]
  wp_conv_pre => rw [array_ro128]
  wp_conv_pre => rw [array_ro16_frame (a.input + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64)]
  wp_conv_pre => rw [array_ro128]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64) 65 47 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 65#64) 8 39 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 65#64 + 8#64) 8 31 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 65#64 + 8#64 + 8#64) 8 23 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 65#64 + 8#64 + 8#64 + 8#64) 8 15 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps 2
  apply SepWP.exact_rechunk32 (a.sp - 79#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  wp_steps
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64) 8 57 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 8#64) 8 49 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 8#64 + 8#64) 1 48 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 8#64 + 8#64 + 1#64) 7 41 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 144#64 + 8#64 + 8#64 + 1#64 + 7#64) 7 34 (by decide)]
  simp only [memRegion_eight, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  apply SepWP.memRegion_bytes (a.sp - 120#64) 7
  intro old7 hold7
  wp_steps 3
  wp_conv_pre => rw [exact_overlap7 _ hold7]
  wp_steps
  simp only [List.getD_cons_zero, List.getD_cons_succ, pack32]
  wp_conv_pre => rw [memRegion_split (a.sp - 113#64) 33 1 (by decide)]
  apply SepWP.exact_forget_source (a.sp - 79#64) [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec, b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec] (by rfl) _ _ _
  wp_conv_pre => rw [show a.sp - 79#64 - 1#64 = a.sp - 80#64 by bv_omega]
  wp_conv_pre => rw [memRegion_split (a.sp - 80#64) 8 40 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 80#64 + 8#64) 8 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 80#64 + 8#64 + 8#64) 1 31 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 113#64) 1 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 113#64 + 1#64) 8 24 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 113#64 + 1#64 + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 113#64 + 1#64 + 8#64 + 8#64) 1 15 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 4096#64) 3929 7 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output) 7 41 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 7#64) 8 33 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 7#64 + 8#64) 8 25 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 7#64 + 8#64 + 8#64) 8 17 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 7#64 + 8#64 + 8#64 + 8#64) 1 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 7#64 + 8#64 + 8#64 + 8#64 + 1#64) 8 8 (by decide)]
  simp only [memRegion_eight, memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  apply SepWP.memRegion_bytes (a.sp - 167#64) 7
  intro tmp7 htmp7
  apply SepWP.memRegion_bytes (a.output) 7
  intro out7 hout7
  have htotal : (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length = tail.length + 33 := by simp [Nat.add_assoc]
  have hres : BitVec.ofNat 64 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail : List UInt8).length - 33#64 = BitVec.ofNat 64 tail.length := by bv_arith
  have htailBound : tail.length < 2^64 := by omega
  have hz : (BitVec.ofNat 64 tail.length = 0#64) ↔ tail = [] := by
    constructor
    · intro hzero
      have hl : tail.length = 0 := by bv_arith
      exact List.length_eq_zero_iff.mp hl
    · rintro rfl; rfl
  simp only [hres]
  have hm := exactArray32_fields [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] tail (by rfl)
  simp only [List.cons_append, List.nil_append] at hm
  simp only [hm]
  by_cases ht : tail = []
  · simp only [ht, ↓reduceIte]
    wp_steps 7
    wp_conv_pre => rw [exact_overlap7_rev _ htmp7]
    wp_steps 4
    close_cells (a.sp - 144#64) 16 2
    wp_conv_pre => rw [memRegion_split (a.sp - 144#64) 7 9 (by decide)]
    apply SepWP.memRegion_bytes (a.sp - 144#64) 7
    intro temp7 htemp7
    wp_steps
    simp only [exact_overlap7 _ htemp7, exact_overlap7 _ hout7]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pack32, exact_extract32_0, exact_extract32_1, exact_extract32_2, exact_extract32_3]
    simp only [inputBytes, scratchBytes, List.map_cons, List.map_nil, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    try simp only [exact_array32_output]
    wp_conv_pre => simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    rw [memRegion_split_sub a.sp 4096 3929 167]
    rw [memRegion_split_sub a.sp 167 7 160]
    rw [memRegion_split_sub a.sp 160 8 152]
    rw [memRegion_split_sub a.sp 152 8 144]
    rw [memRegion_split_sub a.sp 144 7 137]
    rw [memRegion_split_sub a.sp 137 9 128]
    rw [memRegion_split_sub a.sp 128 1 127]
    rw [memRegion_split_sub a.sp 127 7 120]
    rw [memRegion_split_sub a.sp 120 7 113]
    rw [memRegion_split_sub a.sp 113 1 112]
    rw [memRegion_split_sub a.sp 112 8 104]
    rw [memRegion_split_sub a.sp 104 8 96]
    rw [memRegion_split_sub a.sp 96 1 95]
    rw [memRegion_split_sub a.sp 95 15 80]
    rw [memRegion_split_sub a.sp 80 8 72]
    rw [memRegion_split_sub a.sp 72 8 64]
    rw [memRegion_split_sub a.sp 64 1 63]
    rw [memRegion_split_sub a.sp 63 31 32]
    rw [memRegion_split_sub a.sp 32 8 24]
    rw [memRegion_split_sub a.sp 24 8 16]
    rw [memRegion_split_sub a.sp 16 8 8]
    have hxmid : ByteSlice.readLE [b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec, b6.toBitVec, b7.toBitVec, b8.toBitVec, b9.toBitVec, b10.toBitVec, b11.toBitVec, b12.toBitVec, b13.toBitVec, b14.toBitVec] 7 8 = pack64 b7.toBitVec b8.toBitVec b9.toBitVec b10.toBitVec b11.toBitVec b12.toBitVec b13.toBitVec b14.toBitVec := by
      rw [← ByteSlice.pack64_eq_readLE_8]
      rfl
    simp only [hxmid, pack64, List.length_cons, List.length_nil]
    wp_done
  · simp only [ht, ↓reduceIte]
    close_cells (a.sp - 144#64) 16 2
    wp_conv_pre => rw [memRegion_split (a.sp - 144#64) 7 9 (by decide)]
    apply SepWP.memRegion_bytes (a.sp - 144#64) 7
    intro temp7 htemp7
    wp_steps
    simp only [exact_overlap7_rev _ htemp7, exact_overlap7 _ hout7]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pack32, exact_extract32_0, exact_extract32_1, exact_extract32_2, exact_extract32_3]
    simp only [inputBytes, scratchBytes, List.map_cons, pointsToBytesRO_cons]
    simp only [List.replicate_succ, List.replicate_zero, exact_array32_output]
    wp_conv_pre => simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    rw [memRegion_split_sub a.sp 4096 3929 167]
    rw [memRegion_split_sub a.sp 167 7 160]
    rw [memRegion_split_sub a.sp 160 8 152]
    rw [memRegion_split_sub a.sp 152 8 144]
    rw [memRegion_split_sub a.sp 144 7 137]
    rw [memRegion_split_sub a.sp 137 9 128]
    rw [memRegion_split_sub a.sp 128 1 127]
    rw [memRegion_split_sub a.sp 127 7 120]
    rw [memRegion_split_sub a.sp 120 7 113]
    rw [memRegion_split_sub a.sp 113 1 112]
    rw [memRegion_split_sub a.sp 112 8 104]
    rw [memRegion_split_sub a.sp 104 8 96]
    rw [memRegion_split_sub a.sp 96 1 95]
    rw [memRegion_split_sub a.sp 95 15 80]
    rw [memRegion_split_sub a.sp 80 8 72]
    rw [memRegion_split_sub a.sp 72 8 64]
    rw [memRegion_split_sub a.sp 64 1 63]
    rw [memRegion_split_sub a.sp 63 31 32]
    rw [memRegion_split_sub a.sp 32 8 24]
    rw [memRegion_split_sub a.sp 24 8 16]
    rw [memRegion_split_sub a.sp 16 8 8]
    have hz8 : (0 : UInt8).toBitVec = 0#8 := rfl
    simp only [hz8, BitVec.extractLsb'_zero, BitVec.zero_append_zero]
    apply SepWP.bytes_memRegion (a.sp - 167#64) 7 (hn := htmp7)
    wp_done
end CaseStudies.AlloyRlp.Proofs
