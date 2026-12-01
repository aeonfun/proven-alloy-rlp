module

public import CaseStudies.AlloyRlp.Proofs.Array20Slow
public import CaseStudies.AlloyRlp.Proofs.Array20Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem array20_fast [RlpPlaced] (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : UInt8) (tail initial : List UInt8) :
    let prog := rlpPC9.rebase rlpPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_array20")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeArray20 (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 48 :=
    (show initial.length = (arrayRecord (arrayFields (decodeArray20 (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail)))).length by assumption).trans
      (arrayRecord_decode_length 20 (by decide) _)
  have hlength : 21 ≤ (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail : List UInt8).length := by simp
  have hlength_ne : BitVec.ofNat 64 (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail : List UInt8).length ≠ 0#64 := by bv_arith
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 48 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  have hbound : (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail : List UInt8).length < 2^64 := by omega
  have hguard : ConditionHolds .HI (addsPState64
      (BitVec.ofNat 64 (148 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: tail : List UInt8).length - 21#64) 21#64) = false := by
    rw [conditionHolds_hi_addsPState64]
    bv_arith
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre => rw [array_ro16_frame (a.input + 1#64)]
  wp_conv_pre => rw [array_ro128]
  wp_conv_pre => rw [scalar_ro4_frame]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64) 1 63 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64) 8 55 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64) 8 47 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64) 4 43 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64 + 4#64) 11 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64 + 4#64 + 11#64) 8 24 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64 + 4#64 + 11#64 + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64 + 4#64 + 11#64 + 8#64 + 8#64) 4 12 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.sp - 96#64 + 1#64 + 8#64 + 8#64 + 4#64 + 11#64 + 8#64 + 8#64 + 4#64) 8 4 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output) 8 40 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64) 8 32 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64) 8 24 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_split (a.output + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre => rw [array_join_4_8_4]
  wp_steps
  repeat' (wp_step; wp_steps)
  have hm := array20_fields [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] tail (by simp)
  simp only [List.cons_append, List.nil_append] at hm
  simp only [hm, inputBytes, List.map_cons, pointsToBytesRO_cons, scratchBytes]
  have hout := array20_output a.output b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 21 0
  simp only [List.cons_append, List.nil_append] at hout
  simp only [hout]
  wp_conv_pre => simp only [scalar_consumed,
    show BitVec.truncate 32 0#64 = 0#32 from rfl,
    show (0#32 ++ BitVec.truncate 32 (0#64 >>> 32)) = 0#64 from rfl]
  wp_conv_pre => simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
    pointsTo32RO_eq_pointsToBytesRO, unpack32_pack32,
    pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
  wp_done

end CaseStudies.AlloyRlp.Proofs
