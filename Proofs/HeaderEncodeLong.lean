module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodeShort

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem headerEncode_long [RlpPlaced] (flag size : BitVec 64) (initial : List UInt8)
    (hs : 56 ≤ size.toNat) :
    let prog := rlpPC29.rebase rlpPl29.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_encode")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, flag), (.x1, size), (.x2, m.output),
            (.x3, BitVec.ofNat 64 initial.length)])
          [] initial (encodeInto (encodeHeader ⟨flag != 0, size.toNat⟩) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, flag), (.x1, size), (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, flag) (by simp)
  have hx1 := hargs (.x1, size) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hn : size.toNat ≠ 0 := by omega
  have hl : size.toNat.log2 < 64 := (Nat.log2_lt hn).2 size.isLt
  let k := 7 - size.toNat.log2 / 8
  have hk : k ≤ 7 := by omega
  have hshift : size.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes size hn
  have hlength : (encodeHeader ⟨flag != 0, size.toNat⟩).length = 9 - k := by
    change headerLength _ = _
    rw [headerLength_long _ _ hs]
    dsimp only [k]; omega
  have hwidth : size.toNat.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  by_cases hfit : 9 - k ≤ initial.length
  · have hsplit := pointsToBytes_take_drop a.output (9 - k) (initial.map UInt8.toBitVec)
      (by simpa only [List.length_map] using hfit)
    have htake : ((initial.map UInt8.toBitVec).take (9 - k)).length = 9 - k := by
      simp only [List.length_take, List.length_map]; omega
    have hforget : pointsToBytes a.output ((initial.map UInt8.toBitVec).take (9 - k)) ⊢
        memRegion a.output (9 - k) := by
      simpa only [htake] using pointsToBytes_entails_memRegion a.output
        ((initial.map UInt8.toBitVec).take (9 - k))
    wp_conv_pre => rw [hsplit]; simp only [sepConj_assoc]
    refine SepWP.weaken_pre (P' :=
      memRegion a.output (9 - k) ∗
        pointsToBytes (a.output + BitVec.ofNat 64 (9 - k))
          ((initial.map UInt8.toBitVec).drop (9 - k)) ∗
        memRegion (a.sp - 4096#64) 4096 ∗ alloyRlpMultiLib.dataInit rlpMpl)
      (sepConj_mono_left hforget) ?_
    wp_conv_pre => rw [memRegion_split' (n := 1) (k := 8 - k) (by omega) rfl (by omega)]
    wp_cut_codeLoaded
    by_cases hf : flag = 0#64
    all_goals
      wp_steps
      repeat' (wp_step; wp_steps)
      have hcall : rlpPl29.base + 196#64 +
          (rlpMpl.base 38 - rlpPl29.base - 196#64) = rlpMpl.base 38 := by bv_lin
      simp only [hcall]
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_m
      have hsrclen : (unpack64 (rev64 size)).length = 8 := rfl
      have hdl : ((unpack64 (rev64 size)).drop k).length = 8 - k := by
        rw [List.length_drop, hsrclen]
      have hsource := pointsToBytes_take_drop (a.sp - 56#64) k (unpack64 (rev64 size))
        (by rw [hsrclen]; omega)
      wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 56#64) (rev64 size), hsource]
      wp_call rlp_memcpy_cross
        (a.output + 1#64, a.sp - 56#64 + BitVec.ofNat 64 k, (unpack64 (rev64 size)).drop k)
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.bytes_join (a.sp - 56#64) (a.sp - 56#64 + BitVec.ofNat 64 k)
        (unpack64 (rev64 size))
        (xs := (unpack64 (rev64 size)).take k) (ys := (unpack64 (rev64 size)).drop k)
        (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
        (heq := List.take_append_drop k (unpack64 (rev64 size)))
      apply SepWP.bytes_memRegion (a.sp - 56#64) 8 (hn := hsrclen)
      simp only [encodeInto, hlength, hfit, ↓reduceIte, List.map_append,
        encodeHeader_long_bytes _ size hs, hwidth, ← List.map_drop]
      simp [hf, k, pointsToBytes_cons, pointsToBytes_append,
        List.length_drop, hsrclen, BitVec.ofNat_add]
      rw [memRegion_split_sub a.sp 4096 4040 56,
        memRegion_split_sub a.sp 56 8 48, memRegion_split_sub a.sp 48 16 32,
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
