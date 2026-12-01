module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongFields
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The concrete two-byte load and all longer accumulation loops implement
the same unrestricted length-field interpretation. This assembles every
noncanonical/truncated long header before payload decoding or allocation. -/
theorem appendCore_long_field_error [RlpTierCHeapPlaced]
    (first : UInt8) (field tail : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian field) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: (field ++ tail))
        (if bigEndian field ≤ tail.length then 6 else 2)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hw
  · simp at hw
  · exact appendCore_long_2_error first d0 d1 tail
      (by simpa using hp) (by simpa using hz) he
  · exact appendCore_long_3_error first d0 d1 d2 tail
      (by simpa using hp) (by simpa using hz) he
  · exact appendCore_long_4_error first d0 d1 d2 d3 tail
      (by simpa using hp) (by simpa using hz) he
  · exact appendCore_long_5_error first d0 d1 d2 d3 d4 tail
      (by simpa using hp) (by simpa using hz) he
  · exact appendCore_long_6_error first d0 d1 d2 d3 d4 d5 tail
      (by simpa using hp) (by simpa using hz) he
  · exact appendCore_long_7_error first d0 d1 d2 d3 d4 d5 d6 tail
      (by simpa using hp) (by simpa using hz) he
  · have ht : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hw
      omega
    subst rest
    exact appendCore_long_8_error first d0 d1 d2 d3 d4 d5 d6 d7 tail
      (by simpa using hp) (by simpa using hz) he

theorem append_be_fold_ge (digits : List UInt8) (acc : Nat) :
    acc ≤ digits.foldl (fun n b => 256 * n + b.toNat) acc := by
  induction digits generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have hs : acc ≤ 256 * acc + b.toNat := by omega
    exact Nat.le_trans hs (ih _)

/-- A nonzero first digit and at least two length digits necessarily encode
an RLP long-form length. This is independent of the machine optimization. -/
theorem append_long_field_large (field : List UInt8) (hw : 2 ≤ field.length)
    (hz : field.head? ≠ some 0) : 56 ≤ bigEndian field := by
  cases field with
  | nil => simp at hw
  | cons d0 rest =>
    have hn : 0 < d0.toNat := by
      have hne : d0.toNat ≠ 0 := by
        intro he
        have heq : d0 = 0 := by
          apply UInt8.eq_iff_toBitVec_eq.mpr
          exact BitVec.eq_of_toNat_eq he
        exact hz (by simp [heq])
      omega
    cases rest with
    | nil => simp at hw
    | cons d1 tail =>
      have hfold := append_be_fold_ge tail (256 * d0.toNat + d1.toNat)
      simp only [bigEndian, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
      omega

end CaseStudies.AlloyRlp.Proofs
