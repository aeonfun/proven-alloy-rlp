module

public import CaseStudies.AlloyRlp.Proofs.U64Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem u64Scalar_ok [RlpPlaced] (bytes initial : List UInt8) :
    subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 0) rlpPl0.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl false bytes initial)) := by
  have h :
      let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl false bytes initial)) := by
    cases bytes with
    | nil => exact u64_empty initial
    | cons first tail =>
      by_cases hf : ScalarFallback 8 (first :: tail)
      · exact u64_fallback_cons first tail initial hf
      · exact u64_fast first tail initial hf
  dsimp only at h
  simp only [Program.fnAddr_rebase, rlpPC0_fnOff_0x0, BitVec.add_zero] at h
  exact h

theorem u64Scalar_cross17 [RlpPlaced] (bytes initial : List UInt8) :
    subroutine_ok (rlpPC17.rebase rlpPl17.base (fun _ => none)) rlpPl0.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl false bytes initial)) := by
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) (u64Scalar_ok bytes initial)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

arm64_proof_prelude

theorem u64_placed [RlpPlaced] (bytes initial : List UInt8) :
    let prog := rlpPC17.rebase rlpPl17.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeU64 bytes initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  wp_steps
  have ht : rlpPl17.base + 4#64 +
      (rlpPl17.ρ "alloy_rlp_verified::tier_a::decode_scalar::<u64>" - rlpPl17.base - 4#64) =
        rlpPl0.base := by
    have ha : rlpPl17.ρ "alloy_rlp_verified::tier_a::decode_scalar::<u64>" = rlpPl0.base :=
      u64Scalar_address 17
    rw [ha]; bv_lin
  simp only [ht]
  have h_pre : ∀ rv ∈ u64ModeArgs false bytes a,
      (if rv.1 = Reg.xzr ∨ rv.1 = Reg.gpr 31#5 then s0.readReg64 rv.1
        else if rv.1 = Reg.gpr 3#5 then 0#64 else s0.readReg64 rv.1) = rv.2 := by
    intro rv hrv
    change rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length),
      (.x2, a.output), (.gpr 3#5, 0#64)] at hrv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl | rfl | rfl | rfl <;> simp_all
  wp_tailcall (u64Scalar_cross17 bytes initial) a
  wp_done

theorem decodeU64_ok : DecodeU64Correct := by
  intro bytes initial
  refine ⟨by decide, 17, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := u64_placed bytes initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_u64" = rlpPl17.base := by
    have hlook : lookupBlockSym "rlp_decode_u64" alloyRlpMultiLib.blocks = some (17, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl17, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC17.rebase rlpPl17.base (fun _ => none)) rlpPl17.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeU64 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC17_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
