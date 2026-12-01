module

public import CaseStudies.AlloyRlp.Proofs.U64Fallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def exactScalarFields (length : Nat) (fields : Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat :=
  if fields.2.2.2 = 0 then
    if fields.2.2.1 = length then fields else (0, 0, 0, 7)
  else fields

theorem exact_scalar_fields (decode : List UInt8 → DecodeResult Nat) (bytes : List UInt8) :
    scalarFields (decodeExact decode bytes) =
      exactScalarFields bytes.length (scalarFields (decode bytes)) := by
  cases hd : decode bytes with
  | ok result =>
    rcases result with ⟨value, consumed⟩
    by_cases h : consumed = bytes.length <;>
      simp [decodeExact, hd, Except.bind, Bind.bind, scalarFields, exactScalarFields, h,
        DecodeError.code]
  | error error =>
    cases error <;>
      simp [decodeExact, hd, Except.bind, Bind.bind, scalarFields, exactScalarFields,
        DecodeError.code]
    cases ‹RlpError› <;> rfl
theorem exactU64_literal_fields (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    scalarFields (decodeExactU64 (first :: tail)) =
      if first = 0 then (0, 0, 0, 3) else if tail = [] then (first.toNat, 0, 1, 0) else (0, 0, 0, 7) := by
  have hm := u64_literal_fields first tail hp
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : first = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_80_fields (tail : List UInt8) :
    scalarFields (decodeExactU64 (128 :: tail)) = if tail = [] then (0, 0, 1, 0) else (0, 0, 0, 7) := by
  have hm := u64_80_fields tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_81_fields (second : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (129 :: second :: tail)) =
      if second.toNat < 128 then (0, 0, 0, 2) else if tail = [] then (second.toNat, 0, 2, 0) else (0, 0, 0, 7) := by
  have hm := u64_81_fields second tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : second.toNat < 128
  all_goals simp only [hz, ↓reduceIte]
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_82_fields (a b : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (130 :: a :: b :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * a.toNat + b.toNat, 0, 3, 0) else (0, 0, 0, 7) := by
  have hm := u64_82_fields a b tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_83_fields (a b c : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (131 :: a :: b :: c :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * (256 * a.toNat + b.toNat) + c.toNat, 0, 4, 0) else (0, 0, 0, 7) := by
  have hm := u64_83_fields a b c tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_84_fields (a b c d : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (132 :: a :: b :: c :: d :: tail)) =
      if a = 0 then (0, 0, 0, 3) else
        if tail = [] then (256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat, 0, 5, 0)
        else (0, 0, 0, 7) := by
  have hm := u64_84_fields a b c d tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_85_fields (a b c d e : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (133 :: a :: b :: c :: d :: e :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat, 0, 6, 0) else (0, 0, 0, 7) := by
  have hm := u64_85_fields a b c d e tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_86_fields (a b c d e f : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (134 :: a :: b :: c :: d :: e :: f :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat, 0, 7, 0) else (0, 0, 0, 7) := by
  have hm := u64_86_fields a b c d e f tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_87_fields (a b c d e f g : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (135 :: a :: b :: c :: d :: e :: f :: g :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat, 0, 8, 0) else (0, 0, 0, 7) := by
  have hm := u64_87_fields a b c d e f g tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactU64_88_fields (a b c d e f g h : UInt8) (tail : List UInt8) :
    scalarFields (decodeExactU64 (136 :: a :: b :: c :: d :: e :: f :: g :: h :: tail)) =
      if a = 0 then (0, 0, 0, 3) else if tail = [] then (256 * (256 * (256 * (256 * (256 * (256 * (256 * (a.toNat) + b.toNat) + c.toNat) + d.toNat) + e.toNat) + f.toNat) + g.toNat) + h.toNat, 0, 9, 0) else (0, 0, 0, 7) := by
  have hm := u64_88_fields a b c d e f g h tail
  simp only [decodeExactU64, exact_scalar_fields, hm]
  have htailLength : tail.length = 0 ↔ tail = [] := by simp
  by_cases ht : tail = []
  all_goals try by_cases hz : a = 0
  all_goals simp_all [exactScalarFields] <;> omega

theorem exactRemainingSub (n k rest : Nat) (hlen : n = k + rest) (hbound : n < 2^64) :
    (BitVec.ofNat 64 n - BitVec.ofNat 64 k = 0#64) = (rest = 0) := by
  apply propext
  bv_arith

theorem exactRemainingAdd (n k rest : Nat) (hlen : n = k + rest)
    (hbound : n < 2^64) (hk : 0 < k) :
    (BitVec.ofNat 64 n + ~~~(BitVec.ofNat 64 (k - 1)) = 0#64) = (rest = 0) := by
  apply propext
  bv_arith

theorem exactRemainingAddBool (n k rest : Nat) (hlen : n = k + rest)
    (hbound : n < 2^64) (hk : 0 < k) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 (2^64 - k) == 0#64) = decide (rest = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_arith

theorem exactRemainingSubBool (n k rest : Nat) (hlen : n = k + rest) (hbound : n < 2^64) :
    (BitVec.ofNat 64 n - BitVec.ofNat 64 k == 0#64) = decide (rest = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact iff_of_eq (exactRemainingSub n k rest hlen hbound)

end CaseStudies.AlloyRlp.Proofs
