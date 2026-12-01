module

public import CaseStudies.AlloyRlp.Proofs.BytesEncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem bytesEncode_single [RlpPlaced] (b : UInt8) (initial : List UInt8) :
    let prog := rlpPC21.rebase rlpPl21.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_bytes")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, 1#64),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          [b] initial (encodeInto (encodeBytes [b]) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, 1#64), (.x2, a.output),
        (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, 1#64) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hro : pointsToBytesRO a.input [b.toBitVec] = pointsTo8RO a.input b.toBitVec := by
    simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
  by_cases hl : b.toNat < 128
  all_goals
    simp only [scratchBytes, inputBytes, List.map_cons, List.map_nil, hro]
    by_cases hfit : (encodeBytes [b]).length ≤ initial.length
    · refine SepWP.weaken_pre
        (sepConj_mono_right (sepConj_mono_left
          (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
            (encodeBytes [b]).length (by simpa only [List.length_map] using hfit)))) ?_
      simp only [encodeBytes, hl, ↓reduceIte, List.length_cons, List.length_nil] at hfit ⊢
      wp_conv_pre => simp only [sepConj_assoc]
      try (wp_conv_pre => rw [memRegion_split a.output 1 1 (by decide)])
      wp_cut_codeLoaded
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_m
      wp_conv_pre => rw [← hro]
      have hbl : [b.toBitVec].length = 1 := rfl
      first
      | wp_call bytesEncode_memcpyRO_cross (a.output, a.input, [b.toBitVec])
      | wp_call bytesEncode_memcpyRO_cross (a.output + 1#64, a.input, [b.toBitVec])
      wp_steps
      repeat' (wp_step; wp_steps)
      simp [encodeInto, hfit, pointsToBytes_cons, ← List.map_drop]
      rw [memRegion_split_sub a.sp 4096 4032 64,
        memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
        memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done
    · simp only [encodeInto, hfit, ↓reduceIte]
      simp only [encodeBytes, hl, ↓reduceIte, List.length_cons, List.length_nil] at hfit ⊢
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split_sub a.sp 4096 4032 64,
        memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
        memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done

end CaseStudies.AlloyRlp.Proofs
