module

public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

def listCharSyms := sym_chars_of% rlpProg26
theorem listSyms_eq : rlpLib26.text.symbols = toStringSymbols listCharSyms := rfl
theorem listSyms_fresh : allFreshCharSymbols listCharSyms = true := by decide
gen_placed_fnOffs rlpPC26 rlpLib26 listCharSyms listSyms_eq listSyms_fresh

arm64_proof_prelude

theorem payload_list_placed [RlpPlaced] (bytes initial : List UInt8) :
    let prog := rlpPC26.rebase rlpPl26.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_bytes_list")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeBytesList bytes initial)) := by
  dsimp only
  wp_entry
  have hx0 := h_2 (.x0, a.input) (by simp [decoderArgs])
  have hx1 := h_2 (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := h_2 (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 := h_1.trans (fourWords_length _)
  have hbound : bytes.length < 2^64 := by omega
  have hout : a.output.toNat + 32 ≤ 2^64 := by omega
  wp_steps
  have ha : rlpPl26.ρ "alloy_rlp_verified::tier_a::decode_payload" = rlpPl8.base :=
    payload_address 26
  have ht : rlpPl26.base + 4#64 +
      (rlpPl26.ρ "alloy_rlp_verified::tier_a::decode_payload" - rlpPl26.base - 4#64) =
        rlpPl8.base := by rw [ha]; bv_lin
  simp only [ht]
  have h := payload_ok true bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 8) rlpPl8.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (payloadSpec true bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  have hcross := MultiPlacedLib.subroutine_ok_of_block
    (P := rlpPC26.rebase rlpPl26.base (fun _ => none)) (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_tailcall hcross (a.input, a.output)
  simp only [payloadFields_eq, decodeBytesList] at *
  rw [outputWords_fourWords]
  wp_done

theorem headerDecodeBytesList_ok : HeaderDecodeBytesListCorrect := by
  intro bytes initial
  refine ⟨by decide, 26, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := payload_list_placed bytes initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_header_decode_bytes_list" =
      rlpPl26.base := by
    have hlook : lookupBlockSym "rlp_header_decode_bytes_list"
        alloyRlpMultiLib.blocks = some (26, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl26, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC26.rebase rlpPl26.base (fun _ => none)) rlpPl26.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (sliceDecodeSpec rlpMpl decodeBytesList bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC26_fnOff_0x0,
    BitVec.add_zero] using h


end CaseStudies.AlloyRlp.Proofs
