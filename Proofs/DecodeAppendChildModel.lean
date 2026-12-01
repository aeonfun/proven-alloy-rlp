module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendListModel
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- The complete short-string integer rule, with an arbitrary following
payload. This connects the common machine digit decoder to the reviewed model. -/
theorem append_integer_model (first digit : UInt8) (digits suffix : List UInt8)
    (hp : first.toNat = 129 + digits.length) (hw : digits.length ≤ 7)
    (hz : digit.toNat ≠ 0) (hc : digits = [] → 128 ≤ digit.toNat) :
    decodeU64 (first :: digit :: (digits ++ suffix)) =
      .ok (bigEndian (digit :: digits), 2 + digits.length) := by
  have hlt : ¬first.toNat < 128 := by omega
  have hshort : first.toNat ≤ 183 := by omega
  have hwidth : first.toNat - 128 = (digit :: digits).length := by
    simp only [List.length_cons]; omega
  have hcanonical : ¬((digit :: digits).length = 1 ∧ digit.toNat < 128) := by
    intro he
    have heq : digits = [] := List.eq_nil_of_length_eq_zero (by
      simp only [List.length_cons] at he; omega)
    have hh := hc heq
    omega
  have hfull : 1 + (digit :: digits).length ≤ (first :: digit :: (digits ++ suffix)).length := by
    simp only [List.length_cons, List.length_append]; omega
  have htake : (digit :: (digits ++ suffix)).take (digit :: digits).length = digit :: digits := by simp
  have hne : digit ≠ 0 := by intro he; subst digit; exact hz rfl
  have hbound : ¬8 < (digit :: digits).length := by simp only [List.length_cons]; omega
  have hconsumed : 1 + (digit :: digits).length = 2 + digits.length := by
    simp only [List.length_cons]; omega
  simp only [hconsumed] at hfull
  simp only [decodeU64, decodeUInt, decodeBytes, decodeHeader, hlt, hshort, hwidth,
    List.head?_cons, Option.map_some, Option.getD_some, hcanonical, ↓reduceIte,
    explicitHeader, hfull, Except.mapError, Except.bind, Bind.bind, show (false != false) = false from rfl,
    Bool.false_eq_true, List.drop_succ_cons, List.drop_zero, htake, hbound,
    Option.some.injEq, hne, hconsumed]

end CaseStudies.AlloyRlp.Proofs
