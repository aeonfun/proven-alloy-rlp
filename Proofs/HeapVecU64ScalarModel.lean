module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Inline
public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- Every successful u64 item is handled by the real inline path; the outlined
callee's actual caller guard is incompatible with decoding success. -/
theorem heapU64_success_not_fallback (bytes : List UInt8) (value consumed : Nat)
    (ho : decodeUInt 8 bytes = .ok (value, consumed)) : ¬ScalarFallback 8 bytes := by
  intro hf
  obtain ⟨⟨e, he, _⟩, _⟩ := scalar_fallback_model 8 (by decide) bytes hf
  rw [ho] at he
  cases he

/-- Complete canonical short payloads describe every inline payload width.
The bytes after the item are opaque to this independent RLP model. -/
theorem heapU64_payload_model (first : UInt8) (field rest : List UInt8)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 128 + field.length)
    (hz : field.head? ≠ some 0)
    (hc : ∀ b, field = [b] → 128 ≤ b.toNat) :
    decodeUInt 8 (first :: (field ++ rest)) = .ok (bigEndian field, 1 + field.length) := by
  have hfit : 1 + field.length ≤ field.length + rest.length + 1 := by omega
  have hlt : ¬first.toNat < 128 := by omega
  have hle : first.toNat ≤ 183 := by omega
  have hsize : first.toNat - 128 = field.length := by omega
  have hh : decodeHeader (first :: (field ++ rest)) =
      .ok (⟨false, field.length⟩, 1) := by
    by_cases hone : field.length = 1
    · cases field with
      | nil => simp at hone
      | cons b tail =>
        have ht : tail = [] := List.eq_nil_of_length_eq_zero (by simp_all)
        subst tail
        have hb := hc b rfl
        simp [decodeHeader, hlt, hle, hsize, explicitHeader, show ¬b.toNat < 128 by omega]
    · simp [decodeHeader, hlt, hle, hsize, hone, explicitHeader, hfit]
  simp [decodeUInt, decodeBytes, hh, List.take_left, hz, hw.2,
    Except.mapError, Except.bind, Bind.bind]

/-- Leading-zero rejection at widths two through eight follows from the
unchanged independent integer model, before any vector allocation. -/
theorem heapU64_payload_leading_zero (first : UInt8) (field rest : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 128 + field.length) (hz : field.head? = some 0) :
    decodeUInt 8 (first :: (field ++ rest)) = .error (.header .leadingZero) := by
  have hfit : 1 + field.length ≤ field.length + rest.length + 1 := by omega
  have hlt : ¬first.toNat < 128 := by omega
  have hle : first.toNat ≤ 183 := by omega
  have hsize : first.toNat - 128 = field.length := by omega
  have hone : field.length ≠ 1 := by omega
  simp [decodeUInt, decodeBytes, decodeHeader, hlt, hle, hsize, hone,
    explicitHeader, hfit, List.take_left, hz, hw.2,
    Except.mapError, Except.bind, Bind.bind]

end CaseStudies.AlloyRlp.Proofs
