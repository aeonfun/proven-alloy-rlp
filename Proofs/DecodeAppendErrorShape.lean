module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildShape
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem append_item_leading_zero_model (first : UInt8) (tail : List UInt8)
    (hp : 130 ≤ first.toNat ∧ first.toNat ≤ 136)
    (hf : first.toNat - 128 ≤ (0 :: tail : List UInt8).length) :
    decodeU64 (first :: 0 :: tail) = .error (.header .leadingZero) := by
  have hlit : ¬first.toNat < 128 := by omega
  have hshort : first.toNat ≤ 183 := by omega
  have hnone : ¬first.toNat - 128 = 1 := by omega
  have hfull : 1 + (first.toNat - 128) ≤ (first :: 0 :: tail : List UInt8).length := by
    simp only [List.length_cons] at *; omega
  simp only [List.length_cons] at hfull
  have hh : decodeHeader (first :: 0 :: tail) = .ok (⟨false, first.toNat - 128⟩, 1) := by
    simp [decodeHeader, hlit, hshort, hnone, explicitHeader, hfull]
  have hsize : first.toNat - 128 = (first.toNat - 129) + 1 := by omega
  have hbound : ¬8 < min (first.toNat - 128) (0 :: tail : List UInt8).length := by omega
  simp only [decodeU64, decodeUInt, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind,
    show (false != false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    List.drop_succ_cons, List.drop_zero]
  simp only [hsize, List.take_succ_cons, List.length_cons, List.head?_cons,
    Option.some.injEq, ↓reduceIte]
  split <;> simp_all only [List.length_take, List.length_cons] <;> omega

inductive AppendU64ErrorShape : List UInt8 → Prop
  | zero (tail : List UInt8) : AppendU64ErrorShape (0 :: tail)
  | single (digit : UInt8) (tail : List UInt8) (hd : digit.toNat < 128) :
      AppendU64ErrorShape (129 :: digit :: tail)
  | leading (first : UInt8) (tail : List UInt8)
      (hp : 130 ≤ first.toNat ∧ first.toNat ≤ 136)
      (hf : first.toNat - 128 ≤ (0 :: tail : List UInt8).length) :
      AppendU64ErrorShape (first :: 0 :: tail)
  | slow (first : UInt8) (tail : List UInt8) (hf : ScalarFallback 8 (first :: tail)) :
      AppendU64ErrorShape (first :: tail)

/-- Exhaustive malformed nonempty child classification, derived only from
the independent reviewed integer decoder. -/
theorem appendU64ErrorShape_of_decode (bytes : List UInt8) (e : DecodeError)
    (hn : bytes ≠ []) (hd : decodeU64 bytes = .error e) : AppendU64ErrorShape bytes := by
  cases bytes with
  | nil => contradiction
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · by_cases hz : first = 0
      · subst first; exact .zero tail
      · simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, hlit, hz,
          Except.mapError, Except.bind, Bind.bind, bigEndian] at hd
    · by_cases h80 : first.toNat = 128
      · have he : first = 128 := UInt8.toNat_inj.mp h80
        subst first
        simp [decodeU64, decodeUInt, decodeBytes, decodeHeader, explicitHeader,
          Except.mapError, Except.bind, Bind.bind, bigEndian] at hd
      · by_cases hf : ScalarFallback 8 (first :: tail)
        · exact .slow first tail hf
        · have hfirst : 129 ≤ first.toNat ∧ first.toNat ≤ 136 := by
            simp only [ScalarFallback] at hf; omega
          have hfit : first.toNat - 128 ≤ tail.length := by
            simp only [ScalarFallback] at hf; omega
          cases tail with
          | nil => simp only [List.length_nil] at hfit; omega
          | cons digit rest =>
            by_cases hone : first.toNat = 129
            · have he : first = 129 := UInt8.toNat_inj.mp hone
              subst first
              by_cases hsmall : digit.toNat < 128
              · exact .single digit rest hsmall
              · have hm := append_integer_model 129 digit [] rest rfl (by decide)
                  (by omega) (by intro _; omega)
                simp only [List.nil_append] at hm
                rw [hm] at hd
                contradiction
            · by_cases hzero : digit = 0
              · subst digit
                exact .leading first rest ⟨by omega, hfirst.2⟩ hfit
              · let n := first.toNat - 129
                have hnf : n ≤ rest.length := by simp only [List.length_cons] at hfit; omega
                have hlen : (rest.take n).length = n := by simp [Nat.min_eq_left hnf]
                have hp : first.toNat = 129 + (rest.take n).length := by rw [hlen]; omega
                have hw : (rest.take n).length ≤ 7 := by rw [hlen]; omega
                have hzn : digit.toNat ≠ 0 := fun he => hzero (UInt8.toNat_inj.mp he)
                have hc : rest.take n = [] → 128 ≤ digit.toNat := by
                  intro he
                  have heq : (rest.take n).length = 0 := by simp [he]
                  omega
                have hm := append_integer_model first digit (rest.take n) (rest.drop n) hp hw hzn hc
                rw [List.take_append_drop] at hm
                rw [hm] at hd
                contradiction

end CaseStudies.AlloyRlp.Proofs
