module

public import CaseStudies.AlloyRlp.Proofs.Code

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem region32_words (p : BitVec 64) :
    memRegion p 32 ⊢
      ∃∗ a : BitVec 64, ∃∗ b : BitVec 64, ∃∗ c : BitVec 64, ∃∗ d : BitVec 64,
        outputWords p a b c d := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by rfl,
      memRegion_split p 8 24 (by decide),
      memRegion_split (p + 8#64) 8 16 (by decide),
      memRegion_split (p + 8#64 + 8#64) 8 8 (by decide)]
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by bv_lin
  have h24 : p + 16#64 + 8#64 = p + 24#64 := by bv_lin
  rw [h16, h24, memRegion_eight, memRegion_eight, memRegion_eight, memRegion_eight]
  conv => lhs; rw [sepExists_sepConj_left]
  apply Entails.sepExists_elim; intro a
  conv => lhs; rw [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_elim; intro b
  conv => lhs; rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
  apply Entails.sepExists_elim; intro c
  conv => lhs; rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  apply Entails.sepExists_elim; intro d
  exact Entails.sepExists_right a (Entails.sepExists_right b
    (Entails.sepExists_right c (Entails.sepExists_right d (Entails.of_eq (by
      unfold outputWords; ac_rfl)))))

arm64_proof_prelude

theorem empty_ok (pl : Placement) :
    let prog := (headerProg pl).rebase pl.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode") (headerDecodeSpec []) := by
  dsimp only
  wp_entry
  clear hpre
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  refine SepWP.weaken_pre (region32_words _) ?_
  apply SepWP.exists_elim; intro a
  apply SepWP.exists_elim; intro b
  apply SepWP.exists_elim; intro c
  apply SepWP.exists_elim; intro d
  unfold outputWords
  wp_steps
  simp only [expectedOutput, outputFields, decodeHeader, RlpError.code, outputWords]
  wp_done

theorem headerDecodeEmpty_ok : HeaderDecodeEmptyCorrect := by
  refine ⟨by decide, fun pl _ => ?_⟩
  have h := empty_ok pl
  rw [headerProg_rebase] at h
  dsimp only at h
  rw [(PlacedLib.fnAddr_program (lib := alloyRlpHeaderLib) (pl := pl)
    (name := "rlp_header_decode") (off := 0) rfl).1] at h
  exact h

end CaseStudies.AlloyRlp.Proofs
