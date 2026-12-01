module

public import CaseStudies.AlloyRlp.Proofs.U128EncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem u128Encode_long [RlpPlaced] (lo hi : BitVec 64) (initial : List UInt8)
    (hs : 128 ≤ u128Value lo hi) :
    let prog := rlpPC23.rebase rlpPl23.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_u128")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
            (.x3, BitVec.ofNat 64 initial.length)])
          [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, lo), (.x1, hi), (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, lo) (by simp)
  have hx1 := hargs (.x1, hi) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hn : u128Value lo hi ≠ 0 := by omega
  have hl : (u128Value lo hi).log2 < 128 := (Nat.log2_lt hn).2 (u128Value_bound lo hi)
  have hv : u128Value lo hi = lo.toNat + 2^64 * hi.toNat := rfl
  have hs_nat : 128 ≤ lo.toNat + 18446744073709551616 * hi.toNat := hs
  have hor : lo ||| hi ≠ 0#64 := by unfold u128Value at hn; bv_bits
  let k := 15 - (u128Value lo hi).log2 / 8
  have hk : k ≤ 15 := by omega
  have hshift : (if (hi != 0#64) = true then hi.clz else lo.clz + 64#64) >>> 3 =
      BitVec.ofNat 64 k := u128_clz_bytes_selected lo hi hn
  have hlength : (encodeU128 (u128Value lo hi)).length = 17 - k := by
    change u128Length _ = _
    rw [u128Length_long lo hi hs]
    dsimp only [k]; omega
  have hwidth : (u128Value lo hi).log2 / 8 + 1 = 16 - k := by dsimp only [k]; omega
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  by_cases hfit : 17 - k ≤ initial.length
  · have hsplit := pointsToBytes_take_drop a.output (17 - k) (initial.map UInt8.toBitVec)
      (by simpa only [List.length_map] using hfit)
    have htake : ((initial.map UInt8.toBitVec).take (17 - k)).length = 17 - k := by
      simp only [List.length_take, List.length_map]; omega
    have hforget : pointsToBytes a.output ((initial.map UInt8.toBitVec).take (17 - k)) ⊢
        memRegion a.output (17 - k) := by
      simpa only [htake] using pointsToBytes_entails_memRegion a.output
        ((initial.map UInt8.toBitVec).take (17 - k))
    wp_conv_pre => rw [hsplit]; simp only [sepConj_assoc]
    refine SepWP.weaken_pre (P' :=
      memRegion a.output (17 - k) ∗
        pointsToBytes (a.output + BitVec.ofNat 64 (17 - k))
          ((initial.map UInt8.toBitVec).drop (17 - k)) ∗
        memRegion (a.sp - 4096#64) 4096 ∗ alloyRlpMultiLib.dataInit rlpMpl)
      (sepConj_mono_left hforget) ?_
    wp_conv_pre => rw [memRegion_split' (n := 1) (k := 16 - k) (by omega) rfl (by omega)]
    wp_cut_codeLoaded
    wp_steps
    repeat' (wp_step; wp_steps)
    have hcall : rlpPl23.base + 224#64 +
        (rlpMpl.base 38 - rlpPl23.base - 224#64) = rlpMpl.base 38 := by bv_lin
    simp only [hcall]
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    let src := unpack64 (rev64 hi) ++ unpack64 (rev64 lo)
    have hsrclen : src.length = 16 := rfl
    have hdl : (src.drop k).length = 16 - k := by rw [List.length_drop, hsrclen]
    wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 64#64) (rev64 hi),
      pointsTo64_eq_pointsToBytes (a.sp - 56#64) (rev64 lo)]
    apply SepWP.bytes_join (a.sp - 64#64) (a.sp - 56#64) src
      (xs := unpack64 (rev64 hi)) (ys := unpack64 (rev64 lo))
      (hb := by change a.sp - 56#64 = a.sp - 64#64 + 8#64; bv_lin) (heq := rfl)
    have hsource := pointsToBytes_take_drop (a.sp - 64#64) k src
      (by rw [hsrclen]; omega)
    wp_conv_pre => rw [hsource]
    wp_call u128Encode_memcpy_cross
      (a.output + 1#64, a.sp - 64#64 + BitVec.ofNat 64 k, src.drop k)
    wp_steps
    repeat' (wp_step; wp_steps)
    apply SepWP.bytes_join (a.sp - 64#64) (a.sp - 64#64 + BitVec.ofNat 64 k) src
      (xs := src.take k) (ys := src.drop k)
      (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
      (heq := List.take_append_drop k src)
    apply SepWP.bytes_memRegion (a.sp - 64#64) 16 (hn := hsrclen)
    wp_conv_pre => simp only [u128_prefix_extract, u128_encode_prefix k hk]
    simp only [encodeInto, hlength, hfit, ↓reduceIte, List.map_append,
      encodeU128_long_bytes lo hi hs, hwidth, ← List.map_drop]
    simp [src, k, pointsToBytes_cons, pointsToBytes_append,
      List.length_drop, BitVec.ofNat_add]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 16 48, memRegion_split_sub a.sp 48 16 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  · simp only [encodeInto, hlength, hfit, ↓reduceIte]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4064 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done

end CaseStudies.AlloyRlp.Proofs
