module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem heap_header_progress (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) :
    0 < off + header.payloadLength ∧ off + header.payloadLength ≤ bytes.length := by
  have hb := decodeHeader_bounds bytes header off ho
  refine ⟨?_, hb⟩
  cases bytes with
  | nil => simp [decodeHeader] at ho
  | cons first tail =>
    simp only [decodeHeader, explicitHeader] at ho
    repeat' split at ho
    all_goals simp_all
    all_goals try (rcases ho with ⟨rfl, rfl⟩)
    all_goals simp_all
    all_goals omega

theorem heap_uint_progress (width : Nat) (bytes : List UInt8) (value consumed : Nat)
    (ho : decodeUInt width bytes = .ok (value, consumed)) :
    0 < consumed ∧ consumed ≤ bytes.length ∧ value < 256 ^ width := by
  unfold decodeUInt decodeBytes at ho
  cases hh : decodeHeader bytes with
  | error e => simp [hh, Except.mapError, Except.bind, Bind.bind] at ho
  | ok result =>
    rcases result with ⟨header, off⟩
    have hp := heap_header_progress bytes header off hh
    simp only [hh, Except.mapError, Except.bind, Bind.bind] at ho
    cases hlist : header.list
    · simp only [hlist, show (false != false) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ho
      split at ho
      · simp at ho
      · next hwidth =>
        split at ho
        · simp at ho
        · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          refine ⟨hp.1, hp.2, ?_⟩
          exact Nat.lt_of_lt_of_le (bigEndian_lt_pow _)
            (Nat.pow_le_pow_right (by decide) (by omega))
    · simp [hlist] at ho

/-- The mathematical recursion fuel is never a semantic restriction: any fuel
at least the payload's byte length gives the same typed list result. -/
theorem heap_items_fuel (width : Nat) (bytes : List UInt8) (fuel other : Nat)
    (hf : bytes.length ≤ fuel) (hg : bytes.length ≤ other) :
    decodeUIntItems width fuel bytes = decodeUIntItems width other bytes := by
  induction fuel generalizing bytes other with
  | zero =>
    have hb : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bytes
    simp [decodeUIntItems]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [decodeUIntItems]
    | cons first tail =>
      cases other with
      | zero => simp at hg
      | succ other =>
          simp only [decodeUIntItems]
          cases hd : decodeUInt width (first :: tail) with
          | error e => simp [Except.bind, Bind.bind]
          | ok result =>
            rcases result with ⟨value, consumed⟩
            have hp := heap_uint_progress width (first :: tail) value consumed hd
            have hrest := ih ((first :: tail).drop consumed) other
              (by simp only [List.length_drop, List.length_cons] at *; omega)
              (by simp only [List.length_drop, List.length_cons] at *; omega)
            simp [Except.bind, Bind.bind, hrest]

/-- The recursive list proof may use the remaining payload's own byte length,
instead of carrying an artificial decreasing fuel counter through machine code. -/
theorem heap_items_cons (width : Nat) (first : UInt8) (tail : List UInt8) :
    decodeUIntItems width (first :: tail).length (first :: tail) =
      (do
        let (value, consumed) ← decodeUInt width (first :: tail)
        let rest := (first :: tail).drop consumed
        let values ← decodeUIntItems width rest.length rest
        .ok (value :: values)) := by
  simp only [List.length_cons, decodeUIntItems]
  cases hd : decodeUInt width (first :: tail) with
  | error e => simp [Except.bind, Bind.bind]
  | ok result =>
    rcases result with ⟨value, consumed⟩
    have hp := heap_uint_progress width (first :: tail) value consumed hd
    have hf : ((first :: tail).drop consumed).length ≤ tail.length := by
      simp only [List.length_drop, List.length_cons]; omega
    simp only [Except.bind, Bind.bind]
    rw [heap_items_fuel width ((first :: tail).drop consumed) tail.length
      ((first :: tail).drop consumed).length hf (Nat.le_refl _)]

theorem heap_items_length (width fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems width fuel bytes = .ok values) :
    values.length ≤ bytes.length ∧ ∀ value ∈ values, value < 256 ^ width := by
  induction fuel generalizing bytes values with
  | zero =>
    cases bytes <;> simp [decodeUIntItems] at ho
    subst values
    simp
  | succ fuel ih =>
    cases bytes with
    | nil =>
      simp only [decodeUIntItems, Except.ok.injEq] at ho
      subst values
      simp
    | cons first tail =>
      simp only [decodeUIntItems] at ho
      cases hd : decodeUInt width (first :: tail) with
      | error e => simp [hd, Except.bind, Bind.bind] at ho
      | ok result =>
        rcases result with ⟨value, consumed⟩
        have hp := heap_uint_progress width (first :: tail) value consumed hd
        simp only [hd, Except.bind, Bind.bind] at ho
        cases hr : decodeUIntItems width fuel ((first :: tail).drop consumed) with
        | error e => simp [hr] at ho
        | ok rest =>
          simp only [hr, Except.ok.injEq] at ho
          subst values
          have hi := ih _ rest hr
          constructor
          · simp only [List.length_cons, List.length_drop] at *; omega
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hp.2.2
            · exact hi.2 v hv

end CaseStudies.AlloyRlp.Proofs
