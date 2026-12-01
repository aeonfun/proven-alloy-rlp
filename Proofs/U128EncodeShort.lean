module

public import CaseStudies.AlloyRlp.Proofs.U128EncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem u128Encode_short [RlpPlaced] (lo hi : BitVec 64) (initial : List UInt8)
    (hs : u128Value lo hi < 128) :
    let prog := rlpPC23.rebase rlpPl23.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_u128")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
            (.x3, BitVec.ofNat 64 initial.length)])
          [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial))) := by
  have hhi : hi = 0#64 := by unfold u128Value at hs; bv_arith
  subst hi
  simp only [u128Value, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hs ⊢
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, lo), (.x1, 0#64), (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, lo) (by simp)
  have hx1 := hargs (.x1, 0#64) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hlength : (encodeU128 lo.toNat).length = 1 := u64Length_short _ hs
  have hm : encodeU128 lo.toNat = if lo.toNat = 0 then [128] else [UInt8.ofNat lo.toNat] :=
    encodeU64_short _ hs
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  cases initial with
  | nil =>
    simp only [List.length_nil] at hx3
    simp [encodeInto, hlength]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4064 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  | cons b tail =>
    simp only [List.length_cons] at hb hx3
    simp only [encodeInto, hlength, List.length_cons, Nat.succ_le_succ_iff,
      Nat.zero_le, ↓reduceIte]
    rw [hm]
    have hzval : lo.toNat = 0 ↔ lo = 0#64 := by bv_arith
    by_cases hz : lo = 0#64
    all_goals
      simp [hzval, hz, List.map_cons, pointsToBytes_cons, encode_byte_ofNat]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split_sub a.sp 4096 4064 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done

end CaseStudies.AlloyRlp.Proofs
