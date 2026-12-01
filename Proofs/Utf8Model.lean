module

public import CaseStudies.AlloyRlp.Spec.Contracts
public import VerifiedLibraries.RustStd.Spec.CoreFromUtf8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.RustStd

theorem utf8_table_eq :
    alloyRlpPlacedData5 = corePlacedData1 := by decide

set_option maxHeartbeats 2000000 in
theorem utf8_model (bytes : List UInt8) (offset : Nat) :
    runUtf8ValidationLoop offset (bytes.map UInt8.toBitVec) = .ok () ↔
      Utf8Valid bytes := by
  unfold Utf8Valid
  fun_induction utf8Valid bytes generalizing offset
  all_goals rw [runUtf8ValidationLoop.eq_def]
  all_goals
    simp_all +arith +zetaDelta [List.map_cons, isUtf8ContByte,
      continuation, BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj]
  case case4 _ hex =>
    expose_names
    cases rest with
    | nil =>
      intro bad
      simp only [List.map_cons, List.map_nil] at bad
      repeat' split at bad
      all_goals try simp_all
      all_goals omega
    | cons b tail => exact (hex b tail rfl).elim
  case case6 _ hex =>
    expose_names
    cases rest with
    | nil =>
      intro bad
      simp only [List.map_cons, List.map_nil] at bad
      repeat' split at bad
      all_goals try simp_all
      all_goals omega
    | cons b rest =>
      cases rest with
      | nil =>
        intro bad
        simp only [List.map_cons, List.map_nil] at bad
        repeat' split at bad
        all_goals try simp_all
        all_goals omega
      | cons c tail => exact (hex b c tail rfl).elim
  case case8 _ hex =>
    expose_names
    cases rest with
    | nil =>
      intro bad
      simp only [List.map_cons, List.map_nil] at bad
      repeat' split at bad
      all_goals try simp_all
      all_goals omega
    | cons b rest =>
      cases rest with
      | nil =>
        intro bad
        simp only [List.map_cons, List.map_nil] at bad
        repeat' split at bad
        all_goals try simp_all
        all_goals omega
      | cons c rest =>
        cases rest with
        | nil =>
          intro bad
          simp only [List.map_cons, List.map_nil] at bad
          repeat' split at bad
          all_goals try simp_all
          all_goals omega
        | cons d tail => exact (hex b c d tail rfl).elim
  all_goals
    repeat' first
      | split
      | contradiction
    all_goals try simp_all +arith +zetaDelta
    all_goals omega

end CaseStudies.AlloyRlp.Proofs
