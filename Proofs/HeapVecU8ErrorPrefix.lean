module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Canonical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Every malformed payload has a canonical prefix followed by a real
malformed child. Sufficient mathematical fuel excludes artificial exhaustion. -/
theorem heap_u8_items_error_prefix (fuel : Nat) (bytes : List UInt8) (e : DecodeError)
    (hf : bytes.length ≤ fuel) (he : decodeUIntItems 1 fuel bytes = .error e) :
    ∃ (values bad : List UInt8), bytes = heapU8WireList values ++ bad ∧
      bad ≠ [] ∧ decodeUInt 1 bad = .error e := by
  induction fuel generalizing bytes with
  | zero =>
    have hz : bytes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bytes
    simp [decodeUIntItems] at he
  | succ fuel ih =>
    cases bytes with
    | nil => simp [decodeUIntItems] at he
    | cons first tail =>
      simp only [decodeUIntItems] at he
      cases hd : decodeUInt 1 (first :: tail) with
      | error err =>
        simp only [hd, Except.bind, Bind.bind, Except.error.injEq] at he
        subst err
        exact ⟨[], first :: tail, rfl, by simp, hd⟩
      | ok result =>
        rcases result with ⟨value, consumed⟩
        simp only [hd, Except.bind, Bind.bind] at he
        cases hr : decodeUIntItems 1 fuel ((first :: tail).drop consumed) with
        | ok values => simp [hr] at he
        | error err =>
          simp only [hr, Except.error.injEq] at he
          subst err
          have hp := heap_uint_progress 1 (first :: tail) value consumed hd
          have hrest : ((first :: tail).drop consumed).length ≤ fuel := by
            simp only [List.length_drop, List.length_cons] at *
            omega
          obtain ⟨values, bad, hbytes, hbad, he⟩ := ih _ hrest hr
          obtain ⟨byte, hv, hc, hwire⟩ := heap_u8_success_wire (first :: tail) value consumed hd
          refine ⟨byte :: values, bad, ?_, hbad, he⟩
          rw [hwire, hbytes, heapU8WireList_cons, List.append_assoc]

end CaseStudies.AlloyRlp.Proofs
