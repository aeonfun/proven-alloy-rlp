module

public import CaseStudies.AlloyRlp.Proofs.Payload

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem byte_ofNat (n : Nat) : (UInt8.ofNat n).toBitVec = BitVec.ofNat 8 n := rfl

theorem wordLE_length (n : Nat) : (wordLE n).length = 8 := by simp [wordLE]

theorem fourWords_length (fields : Nat × Nat × Nat × Nat) :
    (fourWords fields).length = 32 := by simp [fourWords, wordLE_length]

theorem wordLE_bytes (n : Nat) :
    (wordLE n).map UInt8.toBitVec = unpack64 (BitVec.ofNat 64 n) := by
  simp [wordLE, unpack64, List.range_succ]
  simp only [byte_ofNat]
  repeat' constructor
  all_goals bv_arith

theorem outputWords_fourWords (p : BitVec 64) (a b c d : Nat) :
    outputWords p (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
      (BitVec.ofNat 64 c) (BitVec.ofNat 64 d) =
      pointsToBytes p ((fourWords (a, b, c, d)).map UInt8.toBitVec) := by
  simp only [fourWords, List.map_append, pointsToBytes_append, List.length_append,
    List.length_map, wordLE_length]
  simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes]
  unfold outputWords
  simp only [Nat.reduceAdd]
  ac_rfl

theorem payload_ok [RlpPlaced] (isList : Bool) (bytes : List UInt8) :
    subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 8)
      rlpPl8.base (payloadSpec isList bytes) := by
  have h : let prog := rlpPC8.rebase rlpPl8.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp_verified::tier_a::decode_payload")
        (payloadSpec isList bytes) := by
    cases bytes with
    | nil => exact payload_empty_ok isList
    | cons first tail => exact payload_cons_ok isList first tail
  dsimp only at h
  simp only [Program.fnAddr_rebase, rlpPC8_fnOff_0x0,
    BitVec.add_zero] at h
  exact h

arm64_proof_prelude

theorem payload_string_placed [RlpPlaced] (bytes initial : List UInt8) :
    let prog := rlpPC27.rebase rlpPl27.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_bytes_string")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeBytesString bytes initial)) := by
  dsimp only
  wp_entry
  have hx0 := h_2 (.x0, a.input) (by simp [decoderArgs])
  have hx1 := h_2 (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := h_2 (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 := h_1.trans (fourWords_length _)
  have hbound : bytes.length < 2^64 := by omega
  have hout : a.output.toNat + 32 ≤ 2^64 := by omega
  wp_steps
  have ha : rlpPl27.ρ "alloy_rlp_verified::tier_a::decode_payload" = rlpPl8.base :=
    payload_address 27
  have ht : rlpPl27.base + 4#64 +
      (rlpPl27.ρ "alloy_rlp_verified::tier_a::decode_payload" - rlpPl27.base - 4#64) =
        rlpPl8.base := by rw [ha]; bv_lin
  simp only [ht]
  have h := payload_ok false bytes
  have hcl : subroutine_ok (alloyRlpMultiLib.blockProgram rlpMpl 8) rlpPl8.base
      (alloyRlpMultiLib.withCodeLoaded rlpMpl (payloadSpec false bytes)) :=
    subroutine_ok_mono_entails h (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  have hcross := MultiPlacedLib.subroutine_ok_of_block
    (P := rlpPC27.rebase rlpPl27.base (fun _ => none)) (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_tailcall hcross (a.input, a.output)
  simp only [payloadFields_eq, decodeBytesString] at *
  rw [outputWords_fourWords]
  wp_done

theorem headerDecodeBytesString_ok : HeaderDecodeBytesStringCorrect := by
  intro bytes initial
  refine ⟨by decide, 27, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := payload_string_placed bytes initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_header_decode_bytes_string" =
      rlpPl27.base := by
    have hlook : lookupBlockSym "rlp_header_decode_bytes_string"
        alloyRlpMultiLib.blocks = some (27, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl27, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC27.rebase rlpPl27.base (fun _ => none)) rlpPl27.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (sliceDecodeSpec rlpMpl decodeBytesString bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC27_fnOff_0x0,
    BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
