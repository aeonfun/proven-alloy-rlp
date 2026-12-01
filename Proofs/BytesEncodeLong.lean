module

public import CaseStudies.AlloyRlp.Proofs.BytesEncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem bytesEncode_long [RlpPlaced] (bytes initial : List UInt8)
    (hs : 56 ≤ bytes.length) :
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
  have hb : initial.length < 2^63 := by omega
  have hbs : bytes.length < 2^63 := by omega
  let size := BitVec.ofNat 64 bytes.length
  have hv : size.toNat = bytes.length := by dsimp only [size]; bv_arith
  have hn : size.toNat ≠ 0 := by omega
  have hl : bytes.length.log2 < 64 := by rw [← hv]; exact (Nat.log2_lt hn).2 size.isLt
  let k := 7 - bytes.length.log2 / 8
  have hk : k ≤ 7 := by omega
  have hshift : size.clz >>> 3 = BitVec.ofNat 64 k := by
    simpa only [hv] using clz_bytes size hn
  dsimp only [size] at hshift
  have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = true := by bv_arith
  have hhead :
      (if (56#64).ule (BitVec.ofNat 64 bytes.length) = true then
        9#64 - (BitVec.ofNat 64 bytes.length).clz >>> 3 else 1#64) =
        BitVec.ofNat 64 (9 - k) := by
    rw [hcmp]
    simp only [↓reduceIte, hshift]
    bv_arith
  have hwidth : bytes.length.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
  have hlength : (encodeBytes bytes).length = 9 - k + bytes.length := by
    rw [encodeBytes_not_one bytes (by omega), List.length_append]
    change headerLength _ + _ = _
    rw [headerLength_long false bytes.length hs]
    omega
  have hmodel : (encodeBytes bytes).map UInt8.toBitVec =
      BitVec.ofNat 8 (183 + (8 - k)) ::
        ((unpack64 (rev64 size)).drop k ++ bytes.map UInt8.toBitVec) := by
    rw [encodeBytes_not_one bytes (by omega), List.map_append]
    have hm := encodeHeader_long_bytes false size (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hwidth] at hm
    rw [hm]
    rfl
  simp only [scratchBytes, inputBytes]
  by_cases hfit : 9 - k + bytes.length ≤ initial.length
  · refine SepWP.weaken_pre
      (sepConj_mono_right (sepConj_mono_left
        (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
          (9 - k + bytes.length) (by simpa only [List.length_map] using hfit)))) ?_
    wp_conv_pre => simp only [sepConj_assoc]
    wp_conv_pre => rw [memRegion_split' (n := 1) (k := 8 - k + bytes.length)
      (by omega) rfl (by omega), memRegion_split' (b := a.output + 1#64)
      (n := 8 - k) (k := bytes.length)
      (by omega) rfl (by omega)]
    wp_cut_codeLoaded
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    have hsrclen : (unpack64 (rev64 size)).length = 8 := rfl
    have hdl : ((unpack64 (rev64 size)).drop k).length = 8 - k := by
      rw [List.length_drop, hsrclen]
    have hsource := pointsToBytes_take_drop (a.sp - 88#64) k (unpack64 (rev64 size))
      (by rw [hsrclen]; omega)
    wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 88#64) (rev64 size), hsource]
    apply MultiPlacedLib.seq_codeLoaded (mid := rlpPl21.base + 312#64) hcl_m
    wp_call bytesEncode_memcpy_cross
      (a.output + 1#64, a.sp - 88#64 + BitVec.ofNat 64 k, (unpack64 (rev64 size)).drop k)
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_payload
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.bytes_join (a.sp - 88#64) (a.sp - 88#64 + BitVec.ofNat 64 k)
      (unpack64 (rev64 size))
      (xs := (unpack64 (rev64 size)).take k) (ys := (unpack64 (rev64 size)).drop k)
      (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
      (heq := List.take_append_drop k (unpack64 (rev64 size)))
    apply SepWP.bytes_memRegion (a.sp - 88#64) 8 (hn := hsrclen)
    have hbl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp only [List.length_map]
    wp_call bytesEncode_memcpyRO_cross
      (a.output + 1#64 + BitVec.ofNat 64 (8 - k), a.input, bytes.map UInt8.toBitVec)
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_conv_pre => rw [bytes_long_prefix k hk]
    simp only [encodeInto, hlength, hfit, ↓reduceIte, List.map_append, hmodel, ← List.map_drop]
    simp [pointsToBytes_cons, pointsToBytes_append, hdl, BitVec.ofNat_add]
    wp_conv_pre =>
      rw [show a.output + (BitVec.ofNat 64 (9 - k) + BitVec.ofNat 64 bytes.length) =
        a.output + 1#64 + BitVec.ofNat 64 (8 - k) + BitVec.ofNat 64 bytes.length from by
          rw [show 9 - k = 1 + (8 - k) by omega, BitVec.ofNat_add]
          simp only [BitVec.add_assoc]]
    rw [memRegion_split_sub a.sp 4096 4008 88,
      memRegion_split_sub a.sp 88 8 80, memRegion_split_sub a.sp 80 16 64,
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
