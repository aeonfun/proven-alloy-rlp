module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapBytesLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- A successful nonempty string header determines one actual machine entry
path. This representation is derived from the reviewed wire definition. -/
inductive HeapBytesHeaderShape : List UInt8 → Nat → Nat → Prop
  | literal (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
      HeapBytesHeaderShape (first :: tail) 1 0
  | single (value : UInt8) (suffix : List UInt8) (hp : 128 ≤ value.toNat) :
      HeapBytesHeaderShape (129 :: value :: suffix) 1 1
  | short (first : UInt8) (payload suffix : List UInt8)
      (hp : first.toNat = 128 + payload.length)
      (hn : payload ≠ []) (hs : payload.length ≤ 55) (hne : payload.length ≠ 1) :
      HeapBytesHeaderShape (first :: (payload ++ suffix)) payload.length 1
  | long (first : UInt8) (field payload suffix : List UInt8)
      (hw : 1 ≤ field.length ∧ field.length ≤ 8)
      (hp : first.toNat = 183 + field.length) (hz : field.head? ≠ some 0)
      (hn : payload.length = bigEndian field) (hl : 56 ≤ payload.length) :
      HeapBytesHeaderShape (first :: (field ++ (payload ++ suffix)))
        payload.length (1 + field.length)

theorem heapBytesHeaderShape_of_decode (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = false) (hn : 0 < header.payloadLength) :
    HeapBytesHeaderShape bytes header.payloadLength off := by
  cases bytes with
  | nil => simp [decodeHeader] at ho
  | cons first tail =>
    have hu : first.toNat < 256 := first.toBitVec.isLt
    by_cases h1 : first.toNat < 128
    · simp only [decodeHeader, h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl⟩
      exact .literal first tail h1
    by_cases h2 : first.toNat ≤ 183
    · simp only [decodeHeader, h1, h2, ↓reduceIte] at ho
      split at ho
      · contradiction
      rename_i hcanonical
      unfold explicitHeader at ho
      split at ho
      · rename_i hfull
        simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩
        change 0 < first.toNat - 128 at hn
        by_cases hone : first.toNat - 128 = 1
        · have hfirst : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr
            (BitVec.eq_of_toNat_eq (by change first.toNat = 129; omega))
          subst first
          cases tail with
          | nil => simp at hfull
          | cons value suffix =>
            have hhigh : 128 ≤ value.toNat := by
              simp only [List.head?_cons, Option.map_some, Option.getD_some] at hcanonical
              omega
            exact .single value suffix hhigh
        · let payload := tail.take (first.toNat - 128)
          let suffix := tail.drop (first.toNat - 128)
          have hsize : payload.length = first.toNat - 128 := by
            simp only [payload, List.length_take]
            apply Nat.min_eq_left
            simp only [List.length_cons] at hfull
            omega
          have hsplit : payload ++ suffix = tail := List.take_append_drop _ _
          have hne : payload ≠ [] := by intro hz; simp [hz] at hsize; omega
          rw [← hsplit, ← hsize]
          exact .short first payload suffix (by omega) hne (by omega) (by omega)
      · contradiction
    by_cases h3 : 192 ≤ first.toNat ∧ first.toNat ≤ 247
    · simp only [decodeHeader, h1, h2, h3, and_self, ↓reduceIte, explicitHeader] at ho
      split at ho
      · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩
        contradiction
      · contradiction
    · let width := first.toNat - (if 248 ≤ first.toNat then 247 else 183)
      let field := tail.take width
      have hw : 1 ≤ width ∧ width ≤ 8 := by
        unfold width
        split <;> omega
      simp only [decodeHeader, h1, h2, h3, ↓reduceIte] at ho
      change (if field.length < width then .error .inputTooShort
        else if field.head? = some 0 then .error .leadingZero
        else if 2^64 ≤ bigEndian field then .error .inputTooBig
        else if bigEndian field ≤ 55 then .error .nonCanonicalSize
        else explicitHeader (first :: tail) (decide (248 ≤ first.toNat))
          (bigEndian field) (1 + width)) = .ok (header, off) at ho
      split at ho
      · contradiction
      rename_i htr
      have hfield : field.length = width := by
        have ht : field.length ≤ width := by simp only [field, List.length_take]; omega
        omega
      split at ho
      · contradiction
      rename_i hz
      split at ho
      · contradiction
      split at ho
      · contradiction
      rename_i hlarge
      unfold explicitHeader at ho
      split at ho
      · rename_i hfull
        simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩
        have hstring : ¬248 ≤ first.toNat := by simpa using hl
        let rest := tail.drop width
        let payload := rest.take (bigEndian field)
        let suffix := rest.drop (bigEndian field)
        have hrest : field ++ rest = tail := List.take_append_drop _ _
        have hsplit : payload ++ suffix = rest := List.take_append_drop _ _
        have hsize : payload.length = bigEndian field := by
          simp only [payload, List.length_take]
          apply Nat.min_eq_left
          simp only [rest, List.length_drop, List.length_cons] at *
          omega
        have hwidth : width = field.length := hfield.symm
        rw [← hrest, ← hsplit, hwidth, ← hsize]
        exact .long first field payload suffix (by omega) (by
          have hw' : width = first.toNat - 183 := by simp [width, hstring]
          omega)
          hz hsize (by omega)
      · contradiction


end CaseStudies.AlloyRlp.Proofs
