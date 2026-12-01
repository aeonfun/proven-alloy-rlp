module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeader
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem decodeAppendU64_long_truncated (old : List Nat) (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < appendLongWidth first) :
    decodeAppendU64 old (first :: tail) = ⟨old, 0, appendWrapperErrorCode 2⟩ := by
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : min (appendLongWidth first) tail.length < appendLongWidth first := by
    rw [Nat.min_eq_right (by omega)]
    exact hf
  simp only [appendLongWidth] at hn
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hs, hs', hl, hn,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code,
    appendWrapperErrorCode]

theorem decodeAppendU64_long_zero (old : List Nat) (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : appendLongWidth first ≤ tail.length + 1) :
    decodeAppendU64 old (first :: 0 :: tail) = ⟨old, 0, appendWrapperErrorCode 1⟩ := by
  have hw := appendLongWidth_bounds first hp
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : ¬min (appendLongWidth first) (tail.length + 1) < appendLongWidth first := by omega
  have hz : (List.take (appendLongWidth first) (0 :: tail)).head? = some 0 := by
    cases hk : appendLongWidth first with
    | zero => omega
    | succ k => simp
  simp only [appendLongWidth] at hn hz
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hs, hs', hl, hn, hz,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code,
    appendWrapperErrorCode]

theorem decodeAppendU64_long_one_small (old : List Nat) (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    decodeAppendU64 old (first :: second :: tail) = ⟨old, 0, appendWrapperErrorCode 4⟩ := by
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hle : second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  rcases hp with hp | hp <;>
    simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, hp, hne, hle, hlt,
      bigEndian, Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code,
      appendWrapperErrorCode]

theorem decodeAppendU64_long_field (old : List Nat) (first : UInt8) (field tail : List UInt8)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (he : first.toNat < 248 ∨ tail.length < bigEndian field) :
    decodeAppendU64 old (first :: (field ++ tail)) =
      ⟨old, 0, if bigEndian field ≤ tail.length then 8 else 1⟩ := by
  have hwidth : appendLongWidth first = field.length := by
    unfold appendLongWidth
    split <;> omega
  have hn : ¬first.toNat < 128 := by omega
  have hs : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hbound := bigEndian_fits field hw.2
  have hsize : ¬bigEndian field ≤ 55 := by omega
  have hlength : ¬field.length < field.length := by omega
  have hfull : (1 + field.length + bigEndian field ≤ field.length + tail.length + 1) ↔
      bigEndian field ≤ tail.length := by omega
  have hnotbig : ¬18446744073709551616 ≤ bigEndian field := by omega
  have hwidth' : first.toNat - (if 248 ≤ first.toNat then 247 else 183) =
      field.length := hwidth
  have hh : decodeHeader (first :: (field ++ tail)) =
      if bigEndian field ≤ tail.length then
        .ok (⟨decide (248 ≤ first.toNat), bigEndian field⟩, 1 + field.length)
      else .error .inputTooShort := by
    simp only [decodeHeader, hn, hs, hl, ↓reduceIte, hwidth', List.take_left,
      hlength, hz, hnotbig, hsize, explicitHeader,
      List.length_cons, List.length_append, hfull]
  by_cases hf : bigEndian field ≤ tail.length
  · have hstring : ¬248 ≤ first.toNat := by omega
    simp [decodeAppendU64, decodeBytesList,
      decodeBytes, hh, hf, hstring,
      Except.mapError, Except.bind, Bind.bind, Except.map,
      DecodeError.code]
  · simp [decodeAppendU64, decodeBytesList,
      decodeBytes, hh, hf,
      Except.mapError, Except.bind, Bind.bind, Except.map,
      DecodeError.code, RlpError.code]

end CaseStudies.AlloyRlp.Proofs
