module

public import CaseStudies.AlloyRlp.Proofs.ListLengthLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude

theorem listLength_placed [RlpPlaced] (values : List (BitVec 64)) :
    let prog := rlpPC36.rebase rlpPl36.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_list_length_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)])
          (u64Slice values) [] (listLengthU64 (values.map BitVec.toNat), []) True 8)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 values.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hb : 8 * values.length < 2^63 := by
    have hlen : (u64Slice values).length < 2^63 := by assumption
    simpa only [u64Slice_length] using hlen
  have hp := u64PayloadLength_bound values
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytes_nil]
  by_cases he : values = []
  · subst values
    simp only [listLengthU64_model, u64PayloadLength_nil,
      headerLength_short true 0 (by decide)]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 values.length ≠ 0#64 := by
      have hl : 0 < values.length := List.length_pos_iff.mpr he
      bv_arith
    have htotal : 0 + u64PayloadLength values < 2^64 := by omega
    have hcount : 8 * values.length < 2^64 := by omega
    have hshift : BitVec.ofNat 64 values.length <<< 3 =
        BitVec.ofNat 64 (8 * values.length) := by bv_arith
    wp_steps 4
    wp_call (listLength_loop values 0 he hcount htotal) a.input
    simp only [listLengthU64_model]
    wp_done

theorem listLength_ok : ListLengthU64Correct := by
  intro values
  refine ⟨by decide, 36, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := listLength_placed values
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_list_length_u64" = rlpPl36.base := by
    have hlook : lookupBlockSym "rlp_list_length_u64" alloyRlpMultiLib.blocks = some (36, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl36, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC36.rebase rlpPl36.base (fun _ => none)) rlpPl36.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)])
        (u64Slice values) [] (listLengthU64 (values.map BitVec.toNat), []) True 8))
  simpa only [Program.fnAddr_rebase, rlpPC36_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
