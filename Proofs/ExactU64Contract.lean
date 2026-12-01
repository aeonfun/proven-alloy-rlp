module

public import CaseStudies.AlloyRlp.Proofs.ExactU64Fallback
public import CaseStudies.AlloyRlp.Proofs.ExactU64Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem exactU64Scalar_ok [RlpPlaced] (bytes initial : List UInt8) :
    subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 0) rlpPl0.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl true bytes initial)) := by
  have h :
      let prog := rlpPC0.rebase rlpPl0.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_scalar::<u64>")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl true bytes initial)) := by
    cases bytes with
    | nil => exact exactU64_empty initial
    | cons first tail =>
      by_cases hf : ScalarFallback 8 (first :: tail)
      · exact exactU64_fallback_cons first tail initial hf
      · exact exactU64_fast first tail initial hf
  dsimp only at h
  simp only [Program.fnAddr_rebase, rlpPC0_fnOff_0x0, BitVec.add_zero] at h
  exact h

theorem exactU64Scalar_cross13 [RlpPlaced] (bytes initial : List UInt8) :
    subroutine_ok (rlpPC13.rebase rlpPl13.base (fun _ => none)) rlpPl0.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (u64ModeSpec rlpMpl true bytes initial)) := by
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) (exactU64Scalar_ok bytes initial)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

arm64_proof_prelude

theorem exactU64_placed [RlpPlaced] (bytes initial : List UInt8) :
    let prog := rlpPC13.rebase rlpPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_exact_u64")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (scalarDecodeSpec rlpMpl decodeExactU64 bytes initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  wp_steps
  have ht : rlpPl13.base + 4#64 +
      (rlpPl13.ρ "alloy_rlp_verified::tier_a::decode_scalar::<u64>" - rlpPl13.base - 4#64) =
        rlpPl0.base := by
    have ha : rlpPl13.ρ "alloy_rlp_verified::tier_a::decode_scalar::<u64>" = rlpPl0.base :=
      u64Scalar_address 13
    rw [ha]; bv_lin
  simp only [ht]
  have h_pre : ∀ rv ∈ u64ModeArgs true bytes a,
      (if rv.1 = Reg.xzr ∨ rv.1 = Reg.gpr 31#5 then s0.readReg64 rv.1
        else if rv.1 = Reg.gpr 3#5 then 1#64 else s0.readReg64 rv.1) = rv.2 := by
    intro rv hrv
    change rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length),
      (.x2, a.output), (.gpr 3#5, 1#64)] at hrv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrv
    rcases hrv with rfl | rfl | rfl | rfl <;> simp_all
  wp_tailcall (exactU64Scalar_cross13 bytes initial) a
  wp_done

theorem decodeExactU64_ok : DecodeExactU64Correct := by
  intro bytes initial
  refine ⟨by decide, 13, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := exactU64_placed bytes initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_exact_u64" = rlpPl13.base := by
    have hlook : lookupBlockSym "rlp_decode_exact_u64" alloyRlpMultiLib.blocks = some (13, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl13, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC13.rebase rlpPl13.base (fun _ => none)) rlpPl13.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (scalarDecodeSpec rlpMpl decodeExactU64 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC13_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
