module

public import CaseStudies.AlloyRlp.Proofs.NonZero80
public import CaseStudies.AlloyRlp.Proofs.NonZero81
public import CaseStudies.AlloyRlp.Proofs.NonZero82
public import CaseStudies.AlloyRlp.Proofs.NonZero83
public import CaseStudies.AlloyRlp.Proofs.NonZero84
public import CaseStudies.AlloyRlp.Proofs.NonZero85
public import CaseStudies.AlloyRlp.Proofs.NonZero86
public import CaseStudies.AlloyRlp.Proofs.NonZero87
public import CaseStudies.AlloyRlp.Proofs.NonZero88

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem nz_fast [NonZeroPlaced] (first : UInt8) (tail initial : List UInt8)
    (hfast : ¬ScalarFallback 8 (first :: tail)) :
    let prog := nzPC1.rebase nzPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_nonzero_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded nzMpl
        (nonZeroDecodeSpec nzMpl (first :: tail) initial)) := by
  by_cases hp : first.toNat < 128
  · exact nz_literal first tail initial hfast hp
  · have hsmall : first.toNat ≤ 136 := by
      apply Nat.le_of_not_gt
      intro ht
      exact hfast (Or.inl ht)
    have hcases : first.toNat = 128 ∨ first.toNat = 129 ∨ first.toNat = 130 ∨
        first.toNat = 131 ∨ first.toNat = 132 ∨ first.toNat = 133 ∨
        first.toNat = 134 ∨ first.toNat = 135 ∨ first.toNat = 136 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h
    · exact nz_80 first tail initial hfast h
    · exact nz_81 first tail initial hfast h
    · exact nz_82 first tail initial hfast h
    · exact nz_83 first tail initial hfast h
    · exact nz_84 first tail initial hfast h
    · exact nz_85 first tail initial hfast h
    · exact nz_86 first tail initial hfast h
    · exact nz_87 first tail initial hfast h
    · exact nz_88 first tail initial hfast h

end CaseStudies.AlloyRlp.Proofs
