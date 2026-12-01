module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The reviewed borrowed descriptor-and-byte assertion is exactly the
recursive assertion used by the machine copy loop. No ownership is added and
aliased readonly child slices remain allowed. -/
theorem nestedInputBorrowed_reviewed (input : BitVec 64) (values : List (List UInt8))
    (ptrs : List (BitVec 64)) :
    tierCNestedInput input values ptrs = nestedInputBorrowed input (values.zip ptrs) := by
  induction values generalizing input ptrs with
  | nil => simp [tierCNestedInput, tierCNestedInputRecord, nestedInputBorrowed, inputBytes, sepAll]
  | cons v vs ih =>
    cases ptrs with
    | nil => simp [tierCNestedInput, tierCNestedInputRecord, nestedInputBorrowed, inputBytes, sepAll]
    | cons p ps =>
      simp only [tierCNestedInput, tierCNestedInputRecord, List.zip_cons_cons,
        List.map_cons, List.flatten_cons, sepAll_cons, nestedInputBorrowed]
      change inputBytes input ((wordLE p.toNat ++ wordLE v.length) ++
          tierCNestedInputRecord vs ps) ∗
          (inputBytes p v ∗ sepAll (((vs.zip ps).map fun (v, p) => inputBytes p v))) =
        nestedInputBorrowedChild input p v ∗ nestedInputBorrowed (input + 16#64) (vs.zip ps)
      rw [← ih]
      simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map,
        List.length_append, wordLE_length, wordLE_bytes, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, unpack64_length, ← pointsTo64RO_eq_pointsToBytesRO,
        nestedInputBorrowedChild, tierCNestedInput, Nat.reduceAdd]
      apply Entails.antisymm <;> sep_entail

/-- Capacity words and allocation tokens held separately from the exact
pointer/length/initialized-byte resources read by the actual length pass. -/
def nestedInputCopyTokens (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) : List (List UInt8 × BitVec 64) → SepProp
  | [] => emp
  | (values, data) :: rest =>
    ((record ↦₆₄ BitVec.ofNat 64 values.length) ∗
      if values = [] then ⌜data = 1#64⌝ else
        ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64⌝ ∗
          J.Block γ data values.length) ∗ nestedInputCopyTokens J γ (record + 24#64) rest

/-- Exact ownership bridge from the complete copy helper to the already
proved arbitrary-child length loop; all allocation tokens and capacity words
remain available for the subsequent real cleanup. -/
theorem nestedInputCopied_length (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (children : List (List UInt8 × BitVec 64)) :
    nestedInputCopied J γ record children =
      nestedLengthChildren record children ∗ nestedInputCopyTokens J γ record children := by
  induction children generalizing record with
  | nil => simp [nestedInputCopied, nestedLengthChildren, nestedInputCopyTokens]
  | cons child rest ih =>
    obtain ⟨values, data⟩ := child
    simp only [nestedInputCopied, nestedLengthChildren, nestedInputCopyTokens, ih,
      nestedLengthChild, nestedInputCopiedChild]
    by_cases he : values = []
    · subst values
      simp only [↓reduceIte, List.length_nil, List.map_nil, pointsToBytes_nil, sepConj_emp]
      apply Entails.antisymm <;> sep_entail
    · simp only [he, ↓reduceIte]
      apply Entails.antisymm <;> sep_entail

end CaseStudies.AlloyRlp.Proofs
