module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildModel
public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

inductive AppendU64SuccessShape : List UInt8 → Nat → Nat → Prop
  | small (value : UInt8) (suffix : List UInt8) (hv : value.toNat < 128) :
      AppendU64SuccessShape (appendSmallWire value ++ suffix) value.toNat 1
  | integer (first digit : UInt8) (digits suffix : List UInt8)
      (hp : first.toNat = 129 + digits.length) (hw : digits.length ≤ 7)
      (hz : digit.toNat ≠ 0) (hc : digits = [] → 128 ≤ digit.toNat) :
      AppendU64SuccessShape (first :: digit :: (digits ++ suffix))
        (bigEndian (digit :: digits)) (2 + digits.length)

/-- Every successful reviewed u64 decoding has one of the machine fast-path
shapes. This is derived from decoding, without a wire-format assumption. -/
theorem appendU64SuccessShape_of_decode (bytes : List UInt8) (value consumed : Nat)
    (hd : decodeU64 bytes = .ok (value, consumed)) :
    AppendU64SuccessShape bytes value consumed := by
  cases bytes with
  | nil => simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind] at hd
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · by_cases hz : first = 0
      · subst first
        simp [decodeU64, decodeUInt, decodeBytes, decodeHeader,
          Except.mapError, Except.bind, Bind.bind] at hd
      · have hzn : first.toNat ≠ 0 := fun he => hz (UInt8.toNat_inj.mp he)
        simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, hlit, hz,
          Except.mapError, Except.bind, Bind.bind, bigEndian] at hd
        rcases hd with ⟨rfl, rfl⟩
        simpa only [appendSmallWire, hzn, ↓reduceIte, List.cons_append, List.nil_append]
          using AppendU64SuccessShape.small first tail hlit
    · by_cases h80 : first.toNat = 128
      · have he : first = 128 := UInt8.toNat_inj.mp h80
        subst first
        simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, explicitHeader,
          Except.mapError, Except.bind, Bind.bind, bigEndian] at hd
        rcases hd with ⟨rfl, rfl⟩
        exact AppendU64SuccessShape.small 0 tail (by decide)
      · have hnf : ¬ScalarFallback 8 (first :: tail) := by
          intro hf
          obtain ⟨⟨e, he, _⟩, _⟩ := scalar_fallback_model 8 (by decide) (first :: tail) hf
          change decodeU64 (first :: tail) = .error e at he
          rw [hd] at he
          contradiction
        have hfirst : 129 ≤ first.toNat ∧ first.toNat ≤ 136 := by
          simp only [ScalarFallback] at hnf
          omega
        have hfit : first.toNat - 128 ≤ tail.length := by
          simp only [ScalarFallback] at hnf
          omega
        generalize hfield : tail.take (first.toNat - 128) = field
        generalize hsuffix : tail.drop (first.toNat - 128) = suffix
        have hlen : field.length = first.toNat - 128 := by
          rw [← hfield, List.length_take, Nat.min_eq_left hfit]
        have hsplit : field ++ suffix = tail := by
          simpa only [hfield, hsuffix] using List.take_append_drop (first.toNat - 128) tail
        rw [← hsplit] at hd ⊢
        cases he : field with
        | nil => simp only [he, List.length_nil] at hlen; omega
        | cons digit digits =>
          rw [he] at hd
          simp only [List.cons_append] at hd ⊢
          simp only [he, List.length_cons] at hlen
          have hp : first.toNat = 129 + digits.length := by omega
          have hw : digits.length ≤ 7 := by omega
          have hshort : first.toNat ≤ 183 := by omega
          have hsize : first.toNat - 128 = (digit :: digits).length := by
            simp only [List.length_cons]; omega
          have hfull : 1 + (digit :: digits).length ≤
              (first :: digit :: (digits ++ suffix)).length := by
            simp only [List.length_cons, List.length_append]; omega
          have htake : (digit :: (digits ++ suffix)).take (digit :: digits).length =
              digit :: digits := by simp
          have hc : digits = [] → 128 ≤ digit.toNat := by
            intro hempty
            subst digits
            have hone : first.toNat = 129 := by simpa using hp
            by_cases hb : digit.toNat < 128
            · simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, hone, hb,
                Except.mapError, Except.bind, Bind.bind] at hd
            · omega
          have hz : digit.toNat ≠ 0 := by
            intro hzero
            have hdz : digit = 0 := UInt8.toNat_inj.mp hzero
            subst digit
            have hncan : ¬((0 :: digits : List UInt8).length = 1 ∧ (0 : UInt8).toNat < 128) := by
              intro hh
              have heq : digits = [] := List.eq_nil_of_length_eq_zero (by
                simp only [List.length_cons] at hh; omega)
              have hhc := hc heq
              omega
            simp only [decodeU64, decodeUInt, decodeBytes, decodeHeader, hlit, hshort,
              hsize, List.head?_cons, Option.map_some, Option.getD_some, hncan, ↓reduceIte,
              explicitHeader, hfull, Except.mapError, Except.bind, Bind.bind,
              show (false != false) = false from rfl, Bool.false_eq_true,
              List.drop_succ_cons, List.drop_zero, htake] at hd
            split at hd <;> simp_all
          have hm := append_integer_model first digit digits suffix hp hw hz hc
          try simp only [List.cons_append] at hd
          rw [hm] at hd
          simp only [Except.ok.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          exact .integer first digit digits suffix hp hw hz hc

end CaseStudies.AlloyRlp.Proofs
