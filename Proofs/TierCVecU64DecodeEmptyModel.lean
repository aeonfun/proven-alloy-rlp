module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeSuccessModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- A nonempty payload cannot decode successfully to no elements. -/
theorem tierCU64_empty_items (fuel : Nat) (bytes : List UInt8)
    (ho : decodeUIntItems 8 fuel bytes = .ok []) : bytes = [] := by
  by_cases hn : bytes = []
  · exact hn
  ·
    cases fuel with
    | zero => cases bytes <;> simp [decodeUIntItems] at *
    | succ fuel =>
      obtain ⟨value, consumed, rest, _, _, he⟩ := tierCU64Append_items_cons fuel bytes [] hn ho
      cases he

/-- Canonical complete zero-length list headers are exactly byte 0xc0. -/
theorem tierCU64_empty_header (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hz : header.payloadLength = 0) :
    ∃ suffix, bytes = 192 :: suffix ∧ off = 1 := by
  cases bytes with
  | nil => simp [decodeHeader] at ho
  | cons first tail =>
    by_cases h1 : first.toNat < 128
    · simp only [decodeHeader, h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl⟩
      contradiction
    by_cases h2 : first.toNat ≤ 183
    · simp only [decodeHeader, h1, h2, ↓reduceIte] at ho
      split at ho
      · contradiction
      · unfold explicitHeader at ho
        split at ho
        · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
          rcases ho with ⟨rfl, rfl⟩
          contradiction
        · contradiction
    by_cases h3 : 192 ≤ first.toNat ∧ first.toNat ≤ 247
    · simp only [decodeHeader, h1, h2, h3, and_self, ↓reduceIte, explicitHeader] at ho
      split at ho
      · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩
        have hp : first.toNat = 192 := by dsimp only at hz; omega
        have he : first = 192 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hp)
        exact ⟨tail, by rw [he], rfl⟩
      · contradiction
    · let width := first.toNat - (if 248 ≤ first.toNat then 247 else 183)
      let field := tail.take width
      simp only [decodeHeader, h1, h2, h3, ↓reduceIte] at ho
      change (if field.length < width then .error .inputTooShort
        else if field.head? = some 0 then .error .leadingZero
        else if 2^64 ≤ bigEndian field then .error .inputTooBig
        else if bigEndian field ≤ 55 then .error .nonCanonicalSize
        else explicitHeader (first :: tail) (decide (248 ≤ first.toNat))
          (bigEndian field) (1 + width)) = .ok (header, off) at ho
      split at ho
      · contradiction
      · split at ho
        · contradiction
        · split at ho
          · contradiction
          · split at ho
            · contradiction
            · rename_i hlarge
              unfold explicitHeader at ho
              split at ho
              · simp only [Except.ok.injEq, Prod.mk.injEq] at ho
                rcases ho with ⟨rfl, rfl⟩
                dsimp only at hz
                omega
              · contradiction

/-- Empty reviewed decoder success determines the canonical empty wire prefix,
so the actual empty-wrapper path needs no caller input restriction. -/
theorem tierCVecU64_decode_empty_cases (bytes : List UInt8) (consumed : Nat)
    (ho : decodeVecU64 bytes = .ok ([], consumed)) :
    ∃ suffix, bytes = 192 :: suffix ∧ consumed = 1 := by
  obtain ⟨header, off, hh, hl, hused, hi⟩ := tierCVecU64_decode_success_cases bytes [] consumed ho
  have hp := tierCU64_empty_items _ _ hi
  have hb := decodeHeader_bounds bytes header off hh
  have hz : header.payloadLength = 0 := by
    have hlen := congrArg List.length hp
    simp only [List.length_nil, List.length_take, List.length_drop] at hlen
    omega
  obtain ⟨suffix, hbytes, hoff⟩ := tierCU64_empty_header bytes header off hh hl hz
  exact ⟨suffix, hbytes, by omega⟩

end CaseStudies.AlloyRlp.Proofs
