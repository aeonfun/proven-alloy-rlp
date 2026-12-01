module

public import CaseStudies.AlloyRlp.Spec.TierCHeap
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Items

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- The model fuel imposes no input restriction. Any fuel at least the number
of wire bytes retains the same maximal successful prefix and error. -/
theorem appendUIntItems_fuel (bytes : List UInt8) (fuel other : Nat)
    (hf : bytes.length ≤ fuel) (hg : bytes.length ≤ other) :
    appendUIntItems fuel bytes = appendUIntItems other bytes := by
  induction fuel generalizing bytes other with
  | zero =>
    have hb : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bytes
    simp [appendUIntItems]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [appendUIntItems]
    | cons first tail =>
      cases other with
      | zero => simp at hg
      | succ other =>
        simp only [appendUIntItems]
        cases hd : decodeU64 (first :: tail) with
        | error e => rfl
        | ok result =>
          rcases result with ⟨value, consumed⟩
          dsimp only
          have hp := heap_uint_progress 8 (first :: tail) value consumed hd
          rw [ih ((first :: tail).drop consumed) other
            (by simp only [List.length_drop, List.length_cons] at *; omega)
            (by simp only [List.length_drop, List.length_cons] at *; omega)]

/-- Recurse using the remaining payload's actual byte length. This is the
recurrence used by the machine loop, including after successful partial appends. -/
theorem appendUIntItems_cons (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (hd : decodeU64 (first :: tail) = .ok (value, consumed)) :
    appendUIntItems (first :: tail).length (first :: tail) =
      let r := appendUIntItems ((first :: tail).drop consumed).length
        ((first :: tail).drop consumed)
      { r with values := value :: r.values } := by
  simp only [List.length_cons, appendUIntItems, hd]
  have hp := heap_uint_progress 8 (first :: tail) value consumed hd
  rw [appendUIntItems_fuel ((first :: tail).drop consumed) tail.length
    ((first :: tail).drop consumed).length
    (by simp only [List.length_drop, List.length_cons]; omega) (Nat.le_refl _)]

theorem appendUIntItems_length (fuel : Nat) (bytes : List UInt8) :
    (appendUIntItems fuel bytes).values.length ≤ bytes.length ∧
      ∀ value ∈ (appendUIntItems fuel bytes).values, value < 2^64 := by
  induction fuel generalizing bytes with
  | zero => cases bytes <;> simp [appendUIntItems]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [appendUIntItems]
    | cons first tail =>
      simp only [appendUIntItems]
      cases hd : decodeU64 (first :: tail) with
      | error e => simp
      | ok result =>
        rcases result with ⟨value, consumed⟩
        have hp := heap_uint_progress 8 (first :: tail) value consumed hd
        have ht := ih ((first :: tail).drop consumed)
        constructor
        · simp only [List.length_cons, List.length_drop] at *
          omega
        · intro v hv
          rcases List.mem_cons.mp hv with he | he
          · subst v
            exact hp.2.2
          · exact ht.2 v he

/-- Values already owned by the caller form an unchanged prefix, even when a
later child is malformed. The number of new elements is bounded by wire bytes. -/
theorem decodeAppendU64_prefix (old : List Nat) (bytes : List UInt8) :
    ∃ added : List Nat, (decodeAppendU64 old bytes).values = old ++ added ∧
      added.length ≤ bytes.length ∧ ∀ value ∈ added, value < 2^64 := by
  unfold decodeAppendU64
  cases hd : decodeBytesList bytes with
  | error e => exact ⟨[], by simp, by simp, by simp⟩
  | ok result =>
    rcases result with ⟨payload, consumed⟩
    have ht := appendUIntItems_length payload.length payload
    have hl : payload.length ≤ bytes.length := by
      unfold decodeBytesList decodeBytes at hd
      cases hh : decodeHeader bytes with
      | error e => simp [hh, Except.mapError, Except.bind, Bind.bind] at hd
      | ok header =>
        rcases header with ⟨h, off⟩
        simp only [hh, Except.mapError, Except.bind, Bind.bind] at hd
        split at hd
        · simp at hd
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          simp only [List.length_take, List.length_drop]
          omega
    exact ⟨_, rfl, Nat.le_trans ht.1 hl, ht.2⟩

end CaseStudies.AlloyRlp.Proofs
