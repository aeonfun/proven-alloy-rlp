module

public import CaseStudies.AlloyRlp.Proofs.Decode

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem headerDecode_ok : HeaderDecodeCorrect := by
  intro bytes
  refine ⟨by decide, fun pl _ => ?_⟩
  have h : let prog := (headerProg pl).rebase pl.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "rlp_header_decode") (headerDecodeSpec bytes) := by
    cases bytes with
    | nil => exact empty_ok pl
    | cons first tail => exact cons_ok pl first tail
  rw [headerProg_rebase] at h
  dsimp only at h
  rw [(PlacedLib.fnAddr_program (lib := alloyRlpHeaderLib) (pl := pl)
    (name := "rlp_header_decode") (off := 0) rfl).1] at h
  exact h

end CaseStudies.AlloyRlp.Proofs
