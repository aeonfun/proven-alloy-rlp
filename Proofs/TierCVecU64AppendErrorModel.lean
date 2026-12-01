module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Successfully accepted elements before the first failure. The fuel is the
same structural bound used by the independently reviewed item parser. -/
def tierCU64AppendAccepted : Nat → List UInt8 → List Nat
  | _, [] => []
  | 0, _ :: _ => []
  | fuel + 1, bytes@(_ :: _) =>
    match decodeUInt 8 bytes with
    | .error _ => []
    | .ok (value, consumed) => value :: tierCU64AppendAccepted fuel (bytes.drop consumed)

/-- A failed nonempty item parser either fails immediately, or has a genuine
successful scalar followed by the same reviewed failure on the remaining input. -/
theorem tierCU64Append_items_error (fuel : Nat) (first : UInt8) (tail : List UInt8)
    (e : DecodeError) (he : decodeUIntItems 8 (fuel + 1) (first :: tail) = .error e) :
    decodeUInt 8 (first :: tail) = .error e ∨
      ∃ value consumed, decodeUInt 8 (first :: tail) = .ok (value, consumed) ∧
        decodeUIntItems 8 fuel ((first :: tail).drop consumed) = .error e := by
  cases hc : decodeUInt 8 (first :: tail) with
  | error err =>
    left
    simpa only [decodeUIntItems, hc, Except.bind, Bind.bind, Except.error.injEq] using he
  | ok pair =>
    obtain ⟨value, consumed⟩ := pair
    right
    refine ⟨value, consumed, rfl, ?_⟩
    cases hr : decodeUIntItems 8 fuel ((first :: tail).drop consumed) with
    | error err => simpa [decodeUIntItems, hc, hr, Except.bind, Bind.bind] using he
    | ok values => simp [decodeUIntItems, hc, hr, Except.bind, Bind.bind] at he

/-- Accepted prefix count is bounded by wire bytes even on an error. -/
theorem tierCU64AppendAccepted_length (fuel : Nat) (bytes : List UInt8) :
    (tierCU64AppendAccepted fuel bytes).length ≤ bytes.length := by
  induction fuel generalizing bytes with
  | zero => cases bytes <;> simp [tierCU64AppendAccepted]
  | succ fuel ih =>
    cases bytes with
    | nil => simp [tierCU64AppendAccepted]
    | cons first tail =>
      cases hc : decodeUInt 8 (first :: tail) with
      | error e => simp [tierCU64AppendAccepted, hc]
      | ok pair =>
        obtain ⟨value, consumed⟩ := pair
        have hp := heap_uint_progress 8 (first :: tail) value consumed hc
        have ht := ih ((first :: tail).drop consumed)
        simp only [tierCU64AppendAccepted, hc, List.length_cons]
        simp only [List.length_drop, List.length_cons] at ht hp
        omega

end CaseStudies.AlloyRlp.Proofs
