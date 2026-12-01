module

public import CaseStudies.AlloyRlp.Proofs.U64EncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem u64Encode_short [RlpPlaced] (value : BitVec 64) (initial : List UInt8)
    (hs : value.toNat < 128) :
    let prog := rlpPC24.rebase rlpPl24.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
          [] initial (encodeInto (encodeU64 value.toNat) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, value), (.x1, a.output), (.x2, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hlength : (encodeU64 value.toNat).length = 1 := u64Length_short _ hs
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  cases initial with
  | nil =>
    simp only [List.length_nil] at hx2
    simp [encodeInto, hlength]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4064 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  | cons b tail =>
    simp only [List.length_cons] at hb hx2
    simp only [encodeInto, hlength, List.length_cons, Nat.succ_le_succ_iff,
      Nat.zero_le, ↓reduceIte]
    rw [encodeU64_short _ hs]
    have hzval : value.toNat = 0 ↔ value = 0#64 := by bv_arith
    by_cases hz : value = 0#64
    all_goals
      simp [hzval, hz, List.map_cons, pointsToBytes_cons, encode_byte_ofNat]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split_sub a.sp 4096 4064 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done

end CaseStudies.AlloyRlp.Proofs
