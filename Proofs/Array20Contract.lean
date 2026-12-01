module

public import CaseStudies.AlloyRlp.Proofs.Array20Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem array20_fast_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ArrayFallback 20 (first :: tail)) :
    let prog := rlpPC9.rebase rlpPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_array20")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (arrayDecodeSpec rlpMpl decodeArray20 (first :: tail) initial)) := by
  change ¬(first.toNat ≠ 148 ∨ tail.length < 20) at hfast
  have hp : first.toNat = 148 := by omega
  have htail : 20 ≤ tail.length := by omega
  have he : first = 148 := by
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
                                          exact array20_fast b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 rest initial

theorem decodeArray20_ok : DecodeArray20Correct := by
  intro bytes initial
  refine ⟨by decide, 9, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h :
      let prog := rlpPC9.rebase rlpPl9.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_decode_array20")
        (alloyRlpMultiLib.withCodeLoaded rlpMpl
          (arrayDecodeSpec rlpMpl decodeArray20 bytes initial)) := by
    cases bytes with
    | nil => exact array20_empty initial
    | cons first tail =>
      by_cases hf : ArrayFallback 20 (first :: tail)
      · exact array20_fallback_cons first tail initial hf
      · exact array20_fast_cons first tail initial hf
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_decode_array20" = rlpPl9.base := by
    have hlook : lookupBlockSym "rlp_decode_array20" alloyRlpMultiLib.blocks = some (9, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl9, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC9.rebase rlpPl9.base (fun _ => none)) rlpPl9.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl (arrayDecodeSpec rlpMpl decodeArray20 bytes initial))
  simpa only [Program.fnAddr_rebase, rlpPC9_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
