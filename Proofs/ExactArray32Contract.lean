module

public import CaseStudies.AlloyRlp.Proofs.ExactArray32Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem exactArray32_fast_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ArrayFallback 32 (first :: tail)) :
    let prog := rlpPC12.rebase rlpPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_exact_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeExactArray32 (first :: tail) initial)) := by
  change ¬(first.toNat ≠ 160 ∨ tail.length < 32) at hfast
  have hp : first.toNat = 160 := by omega
  have htail : 32 ≤ tail.length := by omega
  have he : first = 160 := by
    apply UInt8.eq_iff_toBitVec_eq.mpr
    apply BitVec.eq_of_toNat_eq
    exact hp
  subst first
  cases tail with
  | nil => simp only [List.length_nil] at htail; omega
  | cons b0 rest =>
    cases rest with
    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
    | cons b1 rest =>
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
      | cons b2 rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
        | cons b3 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
          | cons b4 rest =>
            cases rest with
            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
            | cons b5 rest =>
              cases rest with
              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
              | cons b6 rest =>
                cases rest with
                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                | cons b7 rest =>
                  cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                  | cons b8 rest =>
                    cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                    | cons b9 rest =>
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                      | cons b10 rest =>
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                        | cons b11 rest =>
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                          | cons b12 rest =>
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                            | cons b13 rest =>
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                              | cons b14 rest =>
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                | cons b15 rest =>
                                  cases rest with
                                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                  | cons b16 rest =>
                                    cases rest with
                                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                    | cons b17 rest =>
                                      cases rest with
                                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                      | cons b18 rest =>
                                        cases rest with
                                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                        | cons b19 rest =>
                                          cases rest with
                                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                          | cons b20 rest =>
                                            cases rest with
                                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                            | cons b21 rest =>
                                              cases rest with
                                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                              | cons b22 rest =>
                                                cases rest with
                                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                | cons b23 rest =>
                                                  cases rest with
                                                  | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                  | cons b24 rest =>
                                                    cases rest with
                                                    | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                    | cons b25 rest =>
                                                      cases rest with
                                                      | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                      | cons b26 rest =>
                                                        cases rest with
                                                        | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                        | cons b27 rest =>
                                                          cases rest with
                                                          | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                          | cons b28 rest =>
                                                            cases rest with
                                                            | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                            | cons b29 rest =>
                                                              cases rest with
                                                              | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                              | cons b30 rest =>
                                                                cases rest with
                                                                | nil => simp only [List.length_cons, List.length_nil] at htail; omega
                                                                | cons b31 rest =>
                                                                  exact exactArray32_fast b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 rest initial

theorem decodeExactArray32_ok : DecodeExactArray32Correct := by
  intro bytes initial
  refine ⟨by decide, 12, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC12.rebase rlpPl12.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_exact_array32")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (arrayDecodeSpec rlpMpl decodeExactArray32 bytes initial)) := by
    cases bytes with
    | nil => exact exactArray32_empty initial
    | cons first tail =>
      by_cases hf : ArrayFallback 32 (first :: tail)
      · exact exactArray32_fallback_cons first tail initial hf
      · exact exactArray32_fast_cons first tail initial hf
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_exact_array32" = rlpPl12.base := by
    have hlook : lookupBlockSym "rlp_decode_exact_array32" alloyRlpMultiLib.blocks = some (12, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl12, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC12.rebase rlpPl12.base (fun _ => none)) rlpPl12.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayDecodeSpec rlpMpl decodeExactArray32 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC12_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
