module

public import CaseStudies.AlloyRlp.Proofs.BytesEncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem bytesEncode_short [RlpPlaced] (bytes initial : List UInt8)
    (hn : bytes.length ≠ 1) (hs : bytes.length < 56) :
    let prog := rlpPC21.rebase rlpPl21.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_bytes")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          bytes initial (encodeInto (encodeBytes bytes) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length),
        (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hlength : (encodeBytes bytes).length = bytes.length + 1 := by
    simp [encodeBytes_short bytes hn hs]
  simp only [scratchBytes, inputBytes]
  by_cases hfit : bytes.length + 1 ≤ initial.length
  · refine SepWP.weaken_pre
      (sepConj_mono_right (sepConj_mono_left
        (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
          (bytes.length + 1) (by simpa only [List.length_map] using hfit)))) ?_
    wp_conv_pre => simp only [sepConj_assoc]
    wp_conv_pre => rw [memRegion_split' (n := 1) (k := bytes.length) (by omega) rfl (by omega)]
    wp_cut_codeLoaded
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    have hdl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp only [List.length_map]
    wp_call bytesEncode_memcpyRO_cross (a.output + 1#64, a.input, bytes.map UInt8.toBitVec)
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => rw [bytes_short_prefix bytes.length hs]
    simp only [encodeInto, hfit, ↓reduceIte, encodeBytes_short bytes hn hs,
      List.map_append, List.map_cons, pointsToBytes_cons, pointsToBytes_append,
      List.length_map, List.length_cons, encode_byte_ofNat, ← List.map_drop, BitVec.ofNat_add]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  · simp only [encodeInto, hlength, hfit, ↓reduceIte]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done

end CaseStudies.AlloyRlp.Proofs
