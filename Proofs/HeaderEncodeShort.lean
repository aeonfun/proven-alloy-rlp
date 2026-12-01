module

public import CaseStudies.AlloyRlp.Proofs.HeaderEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem headerEncode_short [RlpPlaced] (flag size : BitVec 64) (initial : List UInt8)
    (hs : size.toNat < 56) :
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
  simp only [encodeHeader, hs, ↓reduceIte, scratchBytes, inputBytes,
    List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  cases initial with
  | nil =>
    simp only [List.length_nil] at hx3
    simp [encodeInto]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4064 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  | cons b tail =>
    simp only [List.length_cons] at hb hx3
    simp only [encodeInto, List.length_cons, List.length_nil,
      Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, List.drop_succ_cons,
      List.drop_zero, List.singleton_append, List.map_cons, pointsToBytes_cons]
    by_cases hf : flag = 0#64
    all_goals
      simp [hf]
      wp_steps
      repeat' (wp_step; wp_steps)
      wp_conv_pre => simp only [header_string_byte size hs, header_list_byte size hs]
      simp only [encode_byte_ofNat, BitVec.ofNat_add]
      rw [memRegion_split_sub a.sp 4096 4064 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done

end CaseStudies.AlloyRlp.Proofs
