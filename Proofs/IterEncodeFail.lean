module

public import CaseStudies.AlloyRlp.Proofs.IterEncodeSum
public import CaseStudies.AlloyRlp.Proofs.IterEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem listEncode_fail [RlpTierCPlaced] (values : List (BitVec 64)) (initial : List UInt8)
    (hne : values ≠ []) (hfit : ¬listLengthU64 (values.map BitVec.toNat) ≤ initial.length) :
    let prog := tcPC2.rebase tcPl2.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_iter_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (iterCallSpec tcMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          (u64Slice values) initial
          (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, BitVec.ofNat 64 values.length),
        (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hinput : 8 * values.length < 2^63 := by
    have hlen : (u64Slice values).length < 2^63 := by assumption
    simpa only [u64Slice_length] using hlen
  have hb : 8 * values.length < 2^64 := by omega
  have hsum_bound := u64PayloadLength_bound values
  have hsum_lt : u64PayloadLength values < 2^64 := by omega
  have hv : (BitVec.ofNat 64 (u64PayloadLength values)).toNat = u64PayloadLength values := by bv_arith
  have hhead := headerLength_bounds true (BitVec.ofNat 64 (u64PayloadLength values))
  rw [hv] at hhead
  have htotal : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^64 := by omega
  have hshift : BitVec.ofNat 64 values.length <<< 3 = BitVec.ofNat 64 (8 * values.length) := by bv_arith
  have hnz : BitVec.ofNat 64 values.length ≠ 0#64 := by
    have hl : 0 < values.length := List.length_pos_iff.mpr hne
    bv_arith
  simp only [scratchBytes, inputBytes, encodeInto]
  change ¬(encodeListU64 (values.map BitVec.toNat)).length ≤ initial.length at hfit
  simp only [hfit, ↓reduceIte]
  wp_steps 13
  repeat' (wp_step; wp_steps)
  refine SepWP.bind_sepPost
    (iterEncode_first values 0 a.input 0 _ hne (by omega) (by wp_norm_lhs) (by wp_norm_lhs)
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
      (by simp only [Nat.zero_add]; wp_norm_lhs))
    (by sep_frame) ?_
  intro sm hpcm hrunm hregs
  rcases hregs with ⟨hacc, hout, hsp, hlr, hcs⟩
  split_callee_saved hcs
  simp only [Nat.zero_add, wp_norm, arm64_norm] at hacc hout hsp hlr
  have hcompare : (BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values)).ule
      (BitVec.ofNat 64 initial.length) = false := by
    have hi : initial.length < 2^63 := by assumption
    change ¬listLengthU64 (values.map BitVec.toNat) ≤ initial.length at hfit
    rw [listLengthU64_model] at hfit
    bv_arith
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

theorem listEncode_empty [RlpTierCPlaced] (initial : List UInt8) :
    let prog := tcPC2.rebase tcPl2.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_iter_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (iterCallSpec tcMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([] : List (BitVec 64)).length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          (u64Slice []) initial
          (encodeInto (encodeListU64 []) initial) True 8)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, 0#64), (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx1 := hargs (.x1, 0#64) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hm : encodeListU64 [] = [192] := by decide
  simp only [hm, scratchBytes, inputBytes]
  cases initial with
  | nil =>
    simp [encodeInto, List.map_nil, pointsToBytes_nil]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  | cons b tail =>
    have hb : (b :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (b :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at hb ⊢
      bv_arith
    simp [encodeInto, List.map_cons, pointsToBytes_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done

end CaseStudies.AlloyRlp.Proofs.Iter
