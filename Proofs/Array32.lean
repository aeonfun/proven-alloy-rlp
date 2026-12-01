module

public import CaseStudies.AlloyRlp.Proofs.Array32Slow
public import CaseStudies.AlloyRlp.Proofs.Array32Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem array32_fast [RlpPlaced] (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) (tail initial : List UInt8) :
    let prog := rlpPC10.rebase rlpPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeArray32 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeArray32 (160 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: tail)))).length by assumption).trans
      (arrayRecord_decode_length 32 (by decide) _)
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
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64) 1 71 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64) 8 63 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64) 8 55 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64) 8 47 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64 + 8#64) 8 39 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64 + 8#64 + 8#64) 7 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64 + 8#64 + 8#64 + 7#64) 8 24 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64 + 8#64 + 8#64 + 7#64 + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 104#64 + 1#64 + 8#64 + 8#64 + 8#64 + 8#64 + 7#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output) 8 40 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64) 8 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64) 8 24 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_steps
  repeat' (wp_step; wp_steps)
  have hm := array32_fields [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] tail (by simp)
  simp only [List.cons_append, List.nil_append] at hm
  simp only [hm, inputBytes, List.map_cons, pointsToBytesRO_cons, scratchBytes]
  have hout := array32_output a.output b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 33 0
  simp only [hout]
  wp_conv_pre => simp only [scalar_consumed]
  wp_conv_pre => simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
    pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
  rw [memRegion_split_sub a.sp 4096 3976 120]
  rw [memRegion_split_sub a.sp 120 8 112]
  rw [memRegion_split_sub a.sp 112 8 104]
  rw [memRegion_split_sub a.sp 104 1 103]
  rw [memRegion_split_sub a.sp 103 8 95]
  rw [memRegion_split_sub a.sp 95 8 87]
  rw [memRegion_split_sub a.sp 87 8 79]
  rw [memRegion_split_sub a.sp 79 8 71]
  rw [memRegion_split_sub a.sp 71 7 64]
  rw [memRegion_split_sub a.sp 64 8 56]
  rw [memRegion_split_sub a.sp 56 8 48]
  rw [memRegion_split_sub a.sp 48 8 40]
  rw [memRegion_split_sub a.sp 40 8 32]
  rw [memRegion_split_sub a.sp 32 8 24]
  rw [memRegion_split_sub a.sp 24 8 16]
  rw [memRegion_split_sub a.sp 16 8 8]
  wp_done

end CaseStudies.AlloyRlp.Proofs
